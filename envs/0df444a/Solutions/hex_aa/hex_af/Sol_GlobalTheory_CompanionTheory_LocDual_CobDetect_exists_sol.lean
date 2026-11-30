-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocDual.CobDetect.exists_sol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:42:14.279491+00:00
-- url     : https://prove2.me/submissions/f0665dca-b689-4ae3-b20c-3e168a06afa1

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_7a.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GoodOAdicCompleteCompactBasisStatement
import Definitions.hex_4c.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegralOfNormLeOne
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_64.hex_d9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsMore
import Definitions.hex_e1.hex_37.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsLimitOfCauchyAdicFiltration
import Theorems.hex_ac.hex_11.Thm_GlobalTheory_CompanionTheory_LocDual_CobDetect_actQ_mk
import Theorems.hex_bc.hex_d8.Thm_GlobalTheory_CompanionTheory_LocDual_CobDetect_charRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module GlobalTheory.CompanionTheory.LocDual
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocDual GlobalTheory.CompanionTheory.LocDual.CobDetect
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] {O : Type} [CommRing O] [Algebra O LL]
variable {PD} (L1 : WeaklyAdmissibleFiltrations.Lattice (O := O) (charRep (cycLL PD LL)))
namespace GlobalTheory.CompanionTheory.LocDual.CobDetect
theorem _root_.solution (hT : L1.T = LinearMap.range (Algebra.linearMap O LL)) {ϖ : O}
    (hu : algebraMap O LL ϖ ≠ 0) {z : G × G → LL}
    (h : ∀ a : LL, CobO PD L1 (a • z)) (s : ℕ)
    (w : G × G → ↥L1.T) (hw : ∀ x, ((w x : ↥L1.T) : LL) = algebraMap O LL ϖ ^ s * z x)
    (hTop : ∀ (r : ℕ) (z : G × G → LL), (∀ x, algebraMap O LL ϖ ^ r * z x ∈ L1.T) → CobO PD L1 z →
      ∃ f : G → LL, (∀ g, algebraMap O LL ϖ ^ r * f g ∈ L1.T) ∧
        IsLocallyConstant (fun g => (Submodule.Quotient.mk (f g) : LL ⧸ L1.T)) ∧
        ∀ x, ReciprocityTheory.Def.d1 (charRep (cycLL PD LL)) f x - z x ∈ L1.T) (n : ℕ) :
    ∃ c, Sol L1 ϖ w n c := by
  set u := algebraMap O LL ϖ with hudef
  set a : LL := u⁻¹ ^ n * u ^ s with ha
  have hna : u ^ n * a = u ^ s := by
    rw [ha, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hu, one_pow, one_mul]
  obtain ⟨f, hf1, hf2, hf3⟩ := hTop n (a • z) (fun x => by
    have h1 : u ^ n * (a • z) x = ((w x : ↥L1.T) : LL) := by
      rw [hw, Pi.smul_apply, smul_eq_mul, ← mul_assoc, hna]
    rw [h1]
    exact (w x).2) (h a)
  have hsm : ∀ y : ↥L1.T, ((ϖ ^ n • y : ↥L1.T) : LL) = u ^ n * (y : LL) := by
    intro y
    rw [Submodule.coe_smul, Algebra.smul_def, map_pow]
  refine ⟨fun g => Submodule.Quotient.mk (⟨u ^ n * f g, hf1 g⟩ : ↥L1.T), ?_, fun g h' => ?_⟩
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro g₀
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).1 hf2 g₀] with g hg
    have h1 : f g - f g₀ ∈ L1.T := (Submodule.Quotient.eq _).1 hg
    refine (Submodule.Quotient.eq _).2 ((mem_pw L1 ϖ).2 ⟨⟨_, h1⟩, Subtype.ext ?_⟩)
    rw [hsm]
    change u ^ n * f g - u ^ n * f g₀ = _
    ring
  · rw [actQ_mk, ← Submodule.Quotient.mk_sub, ← Submodule.Quotient.mk_add]
    refine (Submodule.Quotient.eq _).2 ((mem_pw L1 ϖ).2 ⟨⟨_, hf3 (g, h')⟩, Subtype.ext ?_⟩)
    rw [hsm]
    change charRep (cycLL PD LL) g (u ^ n * f h') - u ^ n * f (g * h') + u ^ n * f g - ((w (g, h') : ↥L1.T) : LL) =
      u ^ n * (charRep (cycLL PD LL) g (f h') - f (g * h') + f g - (a • z) (g, h'))
    rw [hw, charRep_apply, charRep_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (z (g, h')) * hna
end GlobalTheory.CompanionTheory.LocDual.CobDetect
