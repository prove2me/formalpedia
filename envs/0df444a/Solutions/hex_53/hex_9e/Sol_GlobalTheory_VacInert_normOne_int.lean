-- Prove2me | solution 1 for GlobalTheory.VacInert.normOne_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:58:27.769833+00:00
-- url     : https://prove2.me/submissions/2dfc62dd-448e-49cc-8e71-d3ec405a5134

import Mathlib
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_94.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilDatumPowersUnramifiedEtaTildeStatement
import Definitions.hex_1f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilDatumTwistHeckeCharactersStatement
import Definitions.hex_d2.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumUniqueOnThetaFunctionsStatement
import Definitions.hex_8b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNormOneRootCongruentOddHostField
import Definitions.hex_d4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBaseChangeFiniteAdeleRingEquiv
import Definitions.hex_59.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAdeleRingTensorEquivInfiniteProdFinite
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_1e.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasChr
import Definitions.hex_75.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumFixesVacuumNonSplitPlaceUnramified
import Theorems.hex_27.hex_2e.Thm_GlobalTheory_VacInert_exists_pole_idem
import Theorems.hex_91.hex_a6.Thm_GlobalTheory_VacInert_sigR_mem
import Theorems.hex_cb.hex_9b.Thm_GlobalTheory_VacInert_finPart_cA
import Theorems.hex_2f.hex_0c.Thm_GlobalTheory_VacInert_cA_cA
import Theorems.hex_44.hex_55.Thm_GlobalTheory_VacInert_cA_alg
import Theorems.hex_4c.hex_bd.Thm_GlobalTheory_VacInert_parts_ext
import Theorems.hex_69.hex_60.Thm_GlobalTheory_VacInert_exists_lift
import Theorems.hex_ca.hex_80.Thm_GlobalTheory_VacInert_trace_mem
import Theorems.hex_ca.hex_a8.Thm_GlobalTheory_VacInert_one_int
import Theorems.hex_ff.hex_b4.Thm_GlobalTheory_VacInert_alg_inj
import Theorems.hex_f9.hex_e4.Thm_GlobalTheory_VacInert_idem_below
import Theorems.hex_14.hex_3f.Thm_GlobalTheory_VacInert_placeIdem_facts
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_07.hex_51.Thm_GlobalTheory_AdLat_UnitRoot_trace_mem
import Theorems.hex_a2.hex_9c.Thm_GlobalTheory_DualPairCheck_cA_cA
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_de.hex_8c.Thm_GlobalTheory_HostAdeleIso_exists_finiteAdele_equiv
import Theorems.hex_ec.hex_2a.Thm_GlobalTheory_LatVac_cA_cA
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_15.hex_45.Thm_GlobalTheory_Member_Arch_exists_lift
import Theorems.hex_4f.hex_e4.Thm_GlobalTheory_MovedIdem_cA_cA
import Theorems.hex_f3.hex_a2.Thm_GlobalTheory_MovedIdem_finPart_cA
import Theorems.hex_ec.hex_c2.Thm_GlobalTheory_PlaceIdem_finPart_cA
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_6d.hex_9f.Thm_GlobalTheory_RootExch_cA_cA
import Theorems.hex_ee.hex_6d.Thm_GlobalTheory_SplitCentral_cA_cA
import Theorems.hex_62.hex_9f.Thm_GlobalTheory_SplitCoord_alg_inj
import Theorems.hex_c7.hex_c2.Thm_GlobalTheory_SplitCoord_trace_mem
import Theorems.hex_e6.hex_ad.Thm_GlobalTheory_SplitHeckeLabel_finPart_cA
import Theorems.hex_2b.hex_f1.Thm_GlobalTheory_VacuumCharacter_finPart_cA
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.WeilParts MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.VacInert
variable {D : D7}
set_option maxHeartbeats 1600000
namespace GlobalTheory.VacInert
theorem _root_.solution {v : HeightOneSpectrum (𝓞 D.host.F)} {ε : AF D.host.F} (hε : NonSplitAt D v ε)
    {u : AE D} (hu : cA D u * u = 1) (hs : algebraMap (AF D.host.F) (AE D) ε * (u - 1) = u - 1) :
    finPart D u ∈ intAE D := by
  obtain ⟨ι, -, hι, -⟩ := GlobalTheory.HostAdeleIso.exists_finiteAdele_equiv D
  obtain ⟨hεε, hεi, hεf⟩ := placeIdem_facts hε.1
  obtain ⟨e₀, h1, h2, h3, h4⟩ := exists_pole_idem (ι (finPart D u)) (ι (finPart D (cA D u)))
    (by rw [← map_mul, ← RingHom.map_mul, mul_comm, hu, RingHom.map_one, map_one])
  obtain ⟨e, hei, hef⟩ := exists_lift (ι.symm e₀)
  have he₀ : e₀ = ι (finPart D e) := by rw [hef, RingEquiv.apply_symm_apply]
  subst he₀
  clear hef
  have hee : e * e = e := parts_ext (by rw [RingHom.map_mul, hei, mul_zero])
    (ι.injective (by rw [RingHom.map_mul, map_mul, h1]))
  have key : ∀ f : AE D, f * f = f → finPart D (f * u) ∈ intAE D → e * f = 0 := fun f hf hfu =>
    parts_ext (by rw [RingHom.map_mul, hei, zero_mul, RingHom.map_zero]) (ι.injective (by
      rw [RingHom.map_mul, map_mul, RingHom.map_zero, map_zero]
      refine h4 _ (by rw [← map_mul, ← RingHom.map_mul, hf]) ?_
      rw [← map_mul, ← RingHom.map_mul]
      exact (hι _).1 hfu))
  have hcc : cA D e * cA D e = cA D e := by rw [← RingHom.map_mul, hee]
  have hec : e * cA D e = 0 := key _ hcc (by
    rw [← map_mul, ← RingHom.map_mul] at h2
    have := sigR_mem ((hι _).2 h2)
    rwa [← finPart_cA, RingHom.map_mul, cA_cA] at this)
  have hεε' : algebraMap (AF D.host.F) (AE D) ε * algebraMap (AF D.host.F) (AE D) ε =
      algebraMap (AF D.host.F) (AE D) ε := by rw [← RingHom.map_mul, hεε]
  have hc := cA_alg (D := D) ε
  have hone := one_int (D := D)
  have hεe : e * (1 - algebraMap (AF D.host.F) (AE D) ε) = 0 := key _ (by linear_combination hεε') (by
    rw [show (1 - algebraMap (AF D.host.F) (AE D) ε) * u = 1 - algebraMap (AF D.host.F) (AE D) ε by
      linear_combination -hs, RingHom.map_sub, RingHom.map_one]
    exact sub_mem hone hεf)
  have hεc := congrArg (cA D) hεe
  rw [RingHom.map_mul, RingHom.map_sub, RingHom.map_one, hc, RingHom.map_zero] at hεc
  obtain ⟨a, ha⟩ := trace_mem e
  have haa : a * a = a := alg_inj (D := D) (by
    rw [RingHom.map_mul, ← ha]; linear_combination hee + hcc + 2 * hec)
  have hεa : ε * a = a := alg_inj (D := D) (by
    rw [RingHom.map_mul, ← ha]; linear_combination -hεe - hεc)
  rcases idem_below hε.1 haa hεa with h | h
  · rw [h, RingHom.map_zero] at ha
    have : e = 0 := by linear_combination e * ha - hee - hec
    exact (hι _).2 (h3 (by rw [this, RingHom.map_zero, map_zero]))
  · rw [h] at ha
    exact absurd ⟨e, ⟨hee, hec, v, ε, hε.1, ha⟩, ha⟩ hε.2
end GlobalTheory.VacInert
