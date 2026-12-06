-- Prove2me | solution 1 for GlobalTheory.VacInert.exists_unit_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:01:40.86666+00:00
-- url     : https://prove2.me/submissions/8092787b-8f11-43f1-b27c-4e82746a1e41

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
import Theorems.hex_cb.hex_9b.Thm_GlobalTheory_VacInert_finPart_cA
import Theorems.hex_ca.hex_be.Thm_GlobalTheory_VacInert_infPart_cA
import Theorems.hex_44.hex_55.Thm_GlobalTheory_VacInert_cA_alg
import Theorems.hex_4c.hex_bd.Thm_GlobalTheory_VacInert_parts_ext
import Theorems.hex_69.hex_60.Thm_GlobalTheory_VacInert_exists_lift
import Theorems.hex_ca.hex_a8.Thm_GlobalTheory_VacInert_one_int
import Theorems.hex_14.hex_3f.Thm_GlobalTheory_VacInert_placeIdem_facts
import Theorems.hex_53.hex_9e.Thm_GlobalTheory_VacInert_normOne_int
import Theorems.hex_41.hex_82.Thm_GlobalTheory_VacInert_det_supp
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_79.hex_64.Thm_Formalism_L2_Theta_det_conj_mul
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_95.hex_0b.Thm_GlobalTheory_HostAdeleIso_intAE_mul_mem
import Theorems.hex_15.hex_45.Thm_GlobalTheory_Member_Arch_exists_lift
import Theorems.hex_f3.hex_a2.Thm_GlobalTheory_MovedIdem_finPart_cA
import Theorems.hex_de.hex_69.Thm_GlobalTheory_OddRoot_exists_root_odd
import Theorems.hex_ec.hex_c2.Thm_GlobalTheory_PlaceIdem_finPart_cA
import Theorems.hex_f6.hex_b6.Thm_GlobalTheory_PlaceIdem_infPart_cA
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_08.hex_b6.Thm_GlobalTheory_SplitDetCharacter_det_supp
import Theorems.hex_e6.hex_ad.Thm_GlobalTheory_SplitHeckeLabel_finPart_cA
import Theorems.hex_2b.hex_f1.Thm_GlobalTheory_VacuumCharacter_finPart_cA
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
    (V : HSp D) (g : GA D V) (hg : SuppPl ε V g) : ∃ x : (AE D)ˣ, IsDetRoot V g x ∧ infPart D (x : AE D) = 1 ∧
      algebraMap (AF D.host.F) (AE D) ε * ((x : AE D) - 1) = (x : AE D) - 1 ∧
      finPart D (x : AE D) ∈ intAE D ∧ finPart D ((x⁻¹ : (AE D)ˣ) : AE D) ∈ intAE D := by
  obtain ⟨hεε, hεi, hεf⟩ := placeIdem_facts hε.1
  have hεε' : algebraMap (AF D.host.F) (AE D) ε * algebraMap (AF D.host.F) (AE D) ε =
      algebraMap (AF D.host.F) (AE D) ε := by rw [← RingHom.map_mul, hεε]
  have hc := cA_alg (D := D) ε
  have hs := det_supp _ hεε' _ hg
  have hn := det_conj_mul V g
  have hi := normOne_int hε hn hs
  have hone := one_int (D := D)
  obtain ⟨x, y, hx, hy, hxy, hr, -⟩ := GlobalTheory.OddRoot.exists_root_odd D 1 odd_one _ _ (sub_mem hi hone)
    (one_nsmul _).symm (by rw [← finPart_cA, ← RingHom.map_mul, mul_comm, hn, RingHom.map_one])
  obtain ⟨X, hXi, rfl⟩ := exists_lift x
  obtain ⟨Y, hYi, rfl⟩ := exists_lift y
  change ∃ x : (AE D)ˣ, (x : AE D) = (Formalism.L2.Theta.mt V g).det * cA D x ∧ _
  generalize (Formalism.L2.Theta.mt V g).det = u at *
  generalize algebraMap (AF D.host.F) (AE D) ε = η at *
  have h1 : η * (X * Y) = η := parts_ext (by rw [RingHom.map_mul, hεi, zero_mul])
    (by rw [RingHom.map_mul, RingHom.map_mul, hxy, mul_one])
  have h2 : X = u * cA D X := parts_ext
    (by rw [RingHom.map_mul, infPart_cA, hXi, RingHom.map_zero, mul_zero])
    (by rw [RingHom.map_mul, finPart_cA]; exact hr)
  have h3 : (η * X + (1 - η)) * (η * Y + (1 - η)) = 1 := by
    linear_combination (X * Y - X - Y + 1) * hεε' + h1
  have h4 : ∀ Z, finPart D Z ∈ intAE D → finPart D (η * Z + (1 - η)) ∈ intAE D := fun Z hZ => by
    rw [RingHom.map_add, RingHom.map_mul, RingHom.map_sub, RingHom.map_one]
    exact add_mem (GlobalTheory.HostAdeleIso.intAE_mul_mem D hεf hZ) (sub_mem hone hεf)
  refine ⟨⟨_, _, h3, by rw [mul_comm, h3]⟩, ?_, ?_, ?_, h4 X hx, h4 Y hy⟩
  · change η * X + (1 - η) = u * cA D (η * X + (1 - η))
    rw [RingHom.map_add, RingHom.map_mul, RingHom.map_sub, RingHom.map_one, hc]
    linear_combination η * h2 + hs
  · change infPart D (η * X + (1 - η)) = 1
    rw [RingHom.map_add, RingHom.map_mul, RingHom.map_sub, RingHom.map_one, hεi]
    ring
  · change η * (η * X + (1 - η) - 1) = η * X + (1 - η) - 1
    linear_combination (X - 1) * hεε'
end GlobalTheory.VacInert
