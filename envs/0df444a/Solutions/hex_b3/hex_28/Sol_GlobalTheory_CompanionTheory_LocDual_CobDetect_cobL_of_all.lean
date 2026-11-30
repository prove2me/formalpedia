-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocDual.CobDetect.cobL_of_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T06:12:16.252127+00:00
-- url     : https://prove2.me/submissions/54d39318-5a43-40d7-a1df-dc7ff1f92edd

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
import Theorems.hex_2e.hex_77.Thm_GlobalTheory_CompanionTheory_LocDual_CobDetect_exists_limit
import Theorems.hex_bc.hex_d8.Thm_GlobalTheory_CompanionTheory_LocDual_CobDetect_charRep_apply
import Theorems.hex_c5.hex_e4.Thm_GlobalTheory_CompanionTheory_LocDual_CobDetect_exists_limit_of_cauchy_adic_filtration
import Theorems.hex_ac.hex_2a.Thm_GlobalTheory_CompanionTheory_LocDual_CobDetect_sep_T
import Theorems.hex_65.hex_0f.Thm_GlobalTheory_CompanionTheory_LocDual_CobDetect_exists_scale
import Theorems.hex_aa.hex_af.Thm_GlobalTheory_CompanionTheory_LocDual_CobDetect_exists_sol
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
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
theorem _root_.solution [CompactSpace G] [IsTopologicalRing LL] [IsDomain O] [IsDiscreteValuationRing O]
    [IsFractionRing O LL] (hT : L1.T = LinearMap.range (Algebra.linearMap O LL)) {ϖ : O}
    (hϖ : Irreducible ϖ) (hop : IsOpen (Set.range (algebraMap O LL)))
    (hc : IsAdicComplete (Ideal.span {ϖ}) O)
    (hb : (nhds (0 : LL)).HasBasis (fun _ : ℕ => True)
      (fun n => (fun o : O => algebraMap O LL (ϖ ^ n * o)) '' Set.univ))
    (hfin : ∀ n, Finite ↥(quotientCocycles L1 (pw L1 ϖ n) (stable_pw L1 ϖ n)))
    (hTop : ∀ (r : ℕ) (z : G × G → LL), (∀ x, algebraMap O LL ϖ ^ r * z x ∈ L1.T) → CobO PD L1 z →
      ∃ f : G → LL, (∀ g, algebraMap O LL ϖ ^ r * f g ∈ L1.T) ∧
        IsLocallyConstant (fun g => (Submodule.Quotient.mk (f g) : LL ⧸ L1.T)) ∧
        ∀ x, ReciprocityTheory.Def.d1 (charRep (cycLL PD LL)) f x - z x ∈ L1.T)
    {z : G × G → LL} (hz : Continuous z) (h : ∀ a : LL, CobO PD L1 (a • z)) : CobL PD z := by
  have hinj : Function.Injective (algebraMap O LL) := IsFractionRing.injective O LL
  have hu : algebraMap O LL ϖ ≠ 0 := fun h0 => hϖ.ne_zero (hinj (h0.trans (map_zero _).symm))
  obtain ⟨s, hs⟩ := exists_scale hϖ hop hz
  have hs' : ∀ x, algebraMap O LL ϖ ^ s * z x ∈ L1.T := fun x => (mem_T L1 hT).2 (hs x)
  let w : G × G → ↥L1.T := fun x => ⟨_, hs' x⟩
  obtain ⟨F, hF1, hF2⟩ := exists_limit L1 ϖ w hfin
    (exists_sol L1 hT hu h s w (fun _ => rfl) hTop) (exists_limit_of_cauchy_adic_filtration L1 hT hinj ϖ hc) (sep_T L1 hT hinj ϖ hc)
  have hFc : Continuous fun g => ((F g : ↥L1.T) : LL) := by
    rw [continuous_iff_continuousAt]
    intro g₀
    rw [ContinuousAt, ← tendsto_sub_nhds_zero_iff, hb.tendsto_right_iff]
    intro n _
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).1 (hF1 n) g₀] with g hg
    obtain ⟨y, hy⟩ := (mem_pw L1 ϖ).1 ((Submodule.Quotient.eq _).1 hg)
    obtain ⟨o, ho⟩ := (mem_T L1 hT).1 y.2
    refine ⟨o, trivial, ?_⟩
    have h1 := congrArg Subtype.val hy
    rw [Submodule.coe_smul, Algebra.smul_def, ← ho, ← map_mul] at h1
    exact h1.symm
  refine ⟨fun g => (algebraMap O LL ϖ)⁻¹ ^ s * (F g : LL), continuous_const.mul hFc, ?_⟩
  funext ⟨g, h'⟩
  have h1 : charRep (cycLL PD LL) g (F h' : LL) - (F (g * h') : LL) + (F g : LL) =
      algebraMap O LL ϖ ^ s * z (g, h') := congrArg Subtype.val (hF2 g h')
  change charRep (cycLL PD LL) g ((algebraMap O LL ϖ)⁻¹ ^ s * (F h' : LL)) -
    (algebraMap O LL ϖ)⁻¹ ^ s * (F (g * h') : LL) + (algebraMap O LL ϖ)⁻¹ ^ s * (F g : LL) = z (g, h')
  rw [charRep_apply] at h1 ⊢
  have h2 : (algebraMap O LL ϖ)⁻¹ ^ s * algebraMap O LL ϖ ^ s = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hu, one_pow]
  linear_combination ((algebraMap O LL ϖ)⁻¹ ^ s) * h1 + z (g, h') * h2
end GlobalTheory.CompanionTheory.LocDual.CobDetect
