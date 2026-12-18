-- Prove2me | solution 1 for GlobalTheory.LatConjEll.value_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T00:00:05.254495+00:00
-- url     : https://prove2.me/submissions/1d69f97d-c0ed-4b75-87e3-0d22ffd0075c

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_5d.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsEqOfNatCastMulMem_7c3df9e4aa44986b
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_ba.hex_62.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PartialZetaFunctionalEquation_ee0156e8c041b1a2
import Definitions.hex_41.hex_80.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HeckeTateFunctionalEquationCM_b5d8ee93a05fae49
import Definitions.hex_71.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordInEqOfJet
import Definitions.hex_2d.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FractionalIdealNormEqFiniteIdeleModule
import Definitions.hex_e9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmLatticeDerivClassInvarianceOfHeckeStatement
import Definitions.hex_63.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeWeightTwoContinuationOfFunctionalEquationStatement
import Definitions.hex_c9.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertEisensteinExpansionOfLipschitzHeckeZetaStatement
import Definitions.hex_87.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LipschitzFormulaTotallyRealPoissonStatement
import Definitions.hex_47.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialZetaDenominatorsCMFieldOfSiegelKlingenDelStatement
import Definitions.hex_12.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertEisensteinValueDerivativesViaJetsStatement
import Definitions.hex_6c.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportModularFamilyGL2ZModWeierstrassStatement
import Definitions.hex_78.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinWeierstrassTorsionConjTransportStatement
import Definitions.hex_97.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisConjQExpansionFamilyDiagOneUnitStatement
import Definitions.hex_75.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertFamilyWeierstrassTwistStatement
import Definitions.hex_a5.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeierstrassEisensteinNonholomorphicIdentityStatement
import Definitions.hex_10.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEquivCmTypeRealEmbeddings
import Definitions.hex_de.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitZetaAct
import Definitions.hex_67.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemMulMatSmulOneIff
import Definitions.hex_cc.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertLatticeTwistHasLevel
import Definitions.hex_db.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemPass
import Definitions.hex_af.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistLattice
import Definitions.hex_35.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOneIffIsIntegral
import Definitions.hex_94.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimitiveRat
import Definitions.hex_df.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeValueConjugationOfEllipticCMTheorems
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_83.hex_0d.Thm_GlobalTheory_FlagBundle_Mat_mul_inv
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_14.hex_68.Thm_GlobalTheory_LatConjOne_cmPeriodConstant_eq_of_card_cmType
import Theorems.hex_03.hex_99.Thm_GlobalTheory_LatConjOne_exists_list_count
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_cc.hex_ed.Thm_GlobalTheory_T_hilbertEisenstein_value_derivatives_via_jets
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_65.hex_46.Thm_GlobalTheory_UT_SmallPoint_Ev_mul_pow
import Theorems.hex_b2.hex_1b.Thm_GlobalTheory_UnifPoint_div_eq_iff
import Theorems.hex_59.hex_51.Thm_GlobalTheory_ZH_GlobalGen_IsSec_mul_pow
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain UpperHalfPlane GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.HilbFam GlobalTheory.QFam GlobalTheory.WpFam
open GlobalTheory.LatJet (EisExp FR)
open GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization (Emb)
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (IsDefSum iterD cWt risingFactor DerivFormula lamInf)
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport (IsConjWt upIdele IsLatOf IsInvIdealOf nrm)
open GlobalTheory.ToricTransport (coordIn)
open ReciprocityTheory.ChartRestriction.L1 (IsTauOf)
open scoped Classical nonZeroDivisors MatrixGroups
open GlobalTheory GlobalTheory.LatConjEll
namespace GlobalTheory.LatConjEll
theorem _root_.solution (hE : EisExp) (E : Type) [Field E] [NumberField E] [IsCMField E] (I : Type) [Fintype I] (φ : I → E →+* ℂ)
    (e : I ≃ Emb (FR E)) (θ : E) (τ : ℍ) (Λ : Set E) (L : Lat (FR E)) (n s N d : ℕ) (κ : I → ℕ) (Ch : ℍ → ℂ) (S : ℂ → ℂ)
    (Ω c ω : ℂ) (hf : 2 ≤ Module.finrank ℚ (FR E)) (hs : 1 ≤ s) (hN : 0 < N) (hL : HasLevel N L)
    (he : ∀ i (x : FR E), φ i (x : E) = ((e i x : ℝ) : ℂ)) (hθ : ∀ i, φ i θ = (τ : ℂ)) (hn : 0 < n)
    (hmem : ∀ x : Fin 2 → FR E, x ∈ L ↔ ∃ y ∈ Λ, (n : E) * y = (x 0 : E) * θ + (x 1 : E))
    (hcard : Fintype.card I = Module.finrank ℚ (FR E)) (hD : DerivFormula φ (2 * s) Λ) (hS : IsLatSum φ (2 * s) κ Λ S)
    (hc : c ≠ 0) (hω : ω = Ω * c / (2 * Real.pi * Complex.I)) :
    coordIn E d s κ Ω (S 0) = (-1) ^ (∑ i, κ i) * ((2 * τ.im / Real.sqrt d : ℝ) : ℂ) ^ (∑ i, κ i) *
      (n : ℂ) ^ (2 * s * Module.finrank ℚ (FR E)) * c ^ (2 * s * Module.finrank ℚ (FR E) + 2 * ∑ i, κ i) *
      ((∑ μ ∈ Finset.Iic (fun j ↦ κ (e.symm j)), ((∏ j, rco (2 * s) (κ (e.symm j)) (μ j) : ℤ) : ℂ) *
        (((Real.pi / τ.im : ℝ) : ℂ) / (2 * Real.pi * Complex.I) ^ 2 - Ch τ) ^ (∑ j, (κ (e.symm j) - μ j)) *
          hfun (2 * s) L μ Ch τ) / ω ^ (2 * s * Module.finrank ℚ (FR E) + 2 * ∑ i, κ i)) := by
  obtain ⟨⟨g, hg⟩, hD⟩ := hD
  obtain ⟨u, hu⟩ := GlobalTheory.LatConjOne.exists_list_count κ
  have e1 := ((hD g hg).2 κ u (fun i => by convert hu i)).1 S hS
  have e2 := GlobalTheory.T.hilbertEisenstein_value_derivatives_via_jets hE E I φ e θ τ Λ L n s N g κ u Ch hf hs hN hL he hθ hn hmem hg hu
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have him : ((τ.im : ℝ) : ℂ) ≠ 0 := by exact_mod_cast τ.im_pos.ne'
  have hn0 : (n : ℂ) ^ (2 * s * Module.finrank ℚ (FR E)) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hn.ne')
  have hq : ((2 * Real.pi / Real.sqrt d : ℝ) : ℂ) = ((2 * τ.im / Real.sqrt d : ℝ) : ℂ) * ((Real.pi / τ.im : ℝ) : ℂ) := by
    push_cast; field_simp
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
  rw [coordIn, GlobalTheory.LatConjOne.cmPeriodConstant_eq_of_card_cmType E d (by omega) hcard κ, hcard, hq, mul_pow, hω, div_pow, mul_pow Ω c]
  rw [e1] at e2
  generalize (∑ μ ∈ Finset.Iic (fun j ↦ κ (e.symm j)), (_ : ℂ)) = T at e2 ⊢
  have hcM := pow_ne_zero (2 * s * Module.finrank ℚ (FR E) + 2 * ∑ i, κ i) hc
  have hpM := pow_ne_zero (2 * s * Module.finrank ℚ (FR E) + 2 * ∑ i, κ i) h2pi
  rw [div_eq_iff hpM] at e2
  generalize c ^ (2 * s * Module.finrank ℚ (FR E) + 2 * ∑ i, κ i) = cM at *
  generalize (2 * Real.pi * Complex.I : ℂ) ^ (2 * s * Module.finrank ℚ (FR E) + 2 * ∑ i, κ i) = pM at *
  generalize Ω ^ (2 * s * Module.finrank ℚ (FR E) + 2 * ∑ i, κ i) = W
  have h3 : T / (W * cM / pM) = T * pM * W⁻¹ * cM⁻¹ := by rw [div_div_eq_mul_div, div_eq_mul_inv, mul_inv]; ring
  have h4 : cM * cM⁻¹ = 1 := mul_inv_cancel₀ hcM
  rw [h3]
  linear_combination ((-1) ^ (∑ i, κ i) * ((2 * τ.im / Real.sqrt d : ℝ) : ℂ) ^ (∑ i, κ i) * W⁻¹) * e2 -
    ((-1) ^ (∑ i, κ i) * ((2 * τ.im / Real.sqrt d : ℝ) : ℂ) ^ (∑ i, κ i) * W⁻¹ *
      (n : ℂ) ^ (2 * s * Module.finrank ℚ (FR E)) * T * pM) * h4
end GlobalTheory.LatConjEll
