-- Prove2me | solution 1 for GlobalTheory.InertLoc.exists_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:17:48.146994+00:00
-- url     : https://prove2.me/submissions/6b41306f-d2b9-4734-9ced-a6877efb7fb5

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_cc.hex_31.Def_Formalism_SharpRestriction_Divisibility_KudlaSiegelWeil
import Definitions.hex_d2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertPlaceHeckeDoubleCosetsInverseRepsLabel
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_ba.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHomLatticeIffIntegralMatrixSplitChart
import Definitions.hex_f4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedConjugatePlaceUniformiser
import Definitions.hex_23.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFinWeil
import Definitions.hex_7b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDeltaPsi
import Theorems.hex_a8.hex_a6.Thm_GlobalTheory_InertLoc_exists_chart_cm
import Theorems.hex_f5.hex_c8.Thm_Formalism_FrobeniusOrbits_isCMField_hostE
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d1.hex_56.Thm_Formalism_HC_HostAx_isCMField_hostE
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_28.hex_78.Thm_GlobalTheory_FixedPrime_isInertAt_under
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_54.hex_d5.Thm_GlobalTheory_IdemSupport_supported_group_and_prime_idempotents
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_InertDoubleCoset_inert_of_idem
import Theorems.hex_20.hex_e2.Thm_GlobalTheory_InertDoubleCoset_mem_KsphC_iff
import Theorems.hex_d8.hex_88.Thm_GlobalTheory_NormSum_AdLattice_star_eq_conj
import Theorems.hex_6b.hex_77.Thm_GlobalTheory_PlaceComp_isIdemOf_algebraMap
import Theorems.hex_b5.hex_4b.Thm_GlobalTheory_PlaceComp_unramified
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_fa.hex_31.Thm_GlobalTheory_SplitIdem_star_eq_conj
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Datum Formalism.IndefR.Mult
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.InertLoc
open Formalism.UG (intL IsUnramInv UJ GLint cT bc)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {P : HeightOneSpectrum (𝓞 D.host.E)}
namespace GlobalTheory.InertLoc
theorem _root_.solution (hP : Formalism.DivisionValues.conjPl P = P) {e : AE D} (he : IsPrimeIdem P e e) :
    ∃ (ϖ : LP D P) (σ : LP D P →+* LP D P) (q : ℕ) (π : AE D →+* LP D P), IsUnramInv ϖ σ q ∧ Valued.v (2 : LP D P) = 1 ∧
      Chart e σ π ∧ ∀ V : HSp D, ∃ β ι, Frame V e σ π β ∧ GrpChart V e σ π β ι := by
  haveI : IsCMField D.host.E := D.host.isCMField_hostE
  haveI := GlobalTheory.PlaceComp.unramified (E := D.host.E) D.sp.cm
  have hP' : P.asIdeal.map (Formalism.DivisionValues.cO D.host.E) = P.asIdeal := congrArg HeightOneSpectrum.asIdeal hP
  have hfix : ∀ x : 𝓞 D.host.E, Formalism.DivisionValues.cO D.host.E x ∈ P.asIdeal ↔ x ∈ P.asIdeal := fun x => by
    conv_lhs => rw [← hP']
    exact Ideal.apply_mem_of_equiv_iff
  have h2 : Valued.v (2 : LP D P) = 1 := by
    have h : ((2 : ℕ) : 𝓞 D.host.E) ∉ P.asIdeal := fun h =>
      Formalism.MainNotions.KudlaSiegelWeil.InertConditionsOfHost.not_fixed_ram D P 2 (Or.inl rfl) h (Ideal.ext fun x => by
        rw [Ideal.mem_comap, ← hfix x]
        refine Eq.to_iff (congrArg (· ∈ P.asIdeal) (RingOfIntegers.ext ?_))
        exact (GlobalTheory.SplitIdem.star_eq_conj _ _).symm)
    rw [← map_ofNat (algebraMap D.host.E (LP D P)) 2, GlobalTheory.Idele.valued_algebraMap,
      ← map_ofNat (algebraMap (𝓞 D.host.E) D.host.E) 2, HeightOneSpectrum.valuation_of_algebraMap]
    exact HeightOneSpectrum.intValuation_eq_one_iff.2 h
  obtain ⟨i1, i2, -⟩ := (GlobalTheory.IdemSupport.supported_group_and_prime_idempotents D.sp.X').2.2.1 P e e he
  rcases he with ⟨⟨⟨-, h3, -⟩, h4⟩, -⟩ | ⟨-, ⟨v, ε, ⟨α, rfl, a1, a2⟩, rfl⟩, hPe⟩
  · exfalso
    rw [i2, i1] at h3
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot P.ne_bot
    refine (h4 x hx0).1 hx ?_
    rw [h3, zero_mul, RingHom.map_zero]
    exact zero_mem _
  have he := GlobalTheory.PlaceComp.isIdemOf_algebraMap (E := D.host.E) a1 a2
  have hin0 := GlobalTheory.FixedPrime.isInertAt_under P fun x hx => (hfix x).1 hx
  have hin := GlobalTheory.InertDoubleCoset.inert_of_idem (E := D.host.E) he hPe (by
    by_contra hne
    push Not at hne
    have h1 : P.asIdeal ≤ P.asIdeal ^ 2 := by
      conv_lhs => rw [← show _ = P.asIdeal from hin0]
      exact Ideal.map_le_iff_le_comap.2 fun x hx => hne x _ rfl hx
    exact (Ideal.pow_lt_self _ P.ne_bot P.isPrime.ne_top 2 le_rfl).not_ge h1)
  obtain ⟨ϖ, σ, q, π, hU, hπ, hV⟩ := exists_chart_cm (E := D.host.E) D.sp.cm he hin
  refine ⟨ϖ, σ, q, π, hU, h2, ⟨⟨i1, i2, he.1⟩, hπ⟩, fun V => ?_⟩
  obtain ⟨β, ι, h1, h3, h4, h5, h6⟩ := hV V
  exact ⟨β, ι, h1, h3, h4, h5, fun g => (GlobalTheory.InertDoubleCoset.mem_KsphC_iff V _).trans (h6 g)⟩
end GlobalTheory.InertLoc
