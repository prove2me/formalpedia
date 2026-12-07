-- Prove2me | solution 1 for UpperTheory.GalS.Parts.heckeGaloisFamilyProperties_of_admissible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:49:05.470073+00:00
-- url     : https://prove2.me/submissions/012d41e9-56b8-4dc1-b2e9-63e9ce8da0e5

import Definitions.hex_d5.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PartsGiveDimension
import Definitions.hex_66.hex_00.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeGaloisLocalWeights
import Definitions.hex_98.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeGaloisLocalWeightsDeRham
import Definitions.hex_8a.hex_5b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_GoodRCongr
import Definitions.hex_b9.hex_09.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_SplitBCOfGalIso
import Definitions.hex_bb.hex_73.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_DistinctAbsIrredConstituents
import Definitions.hex_ac.hex_bc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_TraceOfCharpoly
import Definitions.hex_0a.hex_ca.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_ConstituentConditionAtDistinguishedPrime
import Theorems.hex_65.hex_12.Thm_UpperTheory_GalS_Parts_iso_unr_l
import Theorems.hex_4e.hex_4c.Thm_UpperTheory_GalS_Parts_point_determines
import Theorems.hex_04.hex_72.Thm_UpperTheory_GalS_Parts_crys_unram_of_lgc
import Theorems.hex_4a.hex_23.Thm_UpperTheory_GalS_Parts_constituentCondition_of_hodgeJumps
import Theorems.hex_68.hex_13.Thm_UpperTheory_GalS_Parts_constituentCondition_at_distinguishedPrime
import Theorems.hex_c9.hex_f9.Thm_UpperTheory_GalS_Parts_lgc
import Theorems.hex_59.hex_bd.Thm_Formalism_DivisionValues_GluingInclusion_lg
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_ea.hex_75.Thm_Formalism_MainNotions_SumRepresentations_charpoly_clause_of_chebotarev
import Theorems.hex_16.hex_1e.Thm_Formalism_MainNotions_SumRepresentations_exists_GoodR
import Theorems.hex_2a.hex_b8.Thm_Formalism_MainNotions_SumRepresentations_residual_charpoly_of_chebotarev_clause
import Theorems.hex_74.hex_ea.Thm_GlobalTheory_NRows_Inputs_adm1
import Theorems.hex_a3.hex_13.Thm_GlobalTheory_NRows_Inputs_hypO
import Theorems.hex_dd.hex_45.Thm_GlobalTheory_NRows_Parts_lgc
import Theorems.hex_e4.hex_fc.Thm_GlobalTheory_NRows_crys_unram_of_lgc
import Theorems.hex_63.hex_bf.Thm_GlobalTheory_NRows_point_determines
import Theorems.hex_c1.hex_0b.Thm_P2M_GlobalTheory_T_isHeckeGaloisQ_of_isHeckeGalois__33f234ee3d6a
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1
import Theorems.hex_88.hex_15.Thm_UpperTheory_GalS_Nc_of_unr
import Theorems.hex_dc.hex_dd.Thm_UpperTheory_GalS_Sqf_of_unr
import Theorems.hex_28.hex_e7.Thm_UpperTheory_GalS_Tm_of_unr
import Theorems.hex_93.hex_e5.Thm_UpperTheory_GalS_heckeQ
import Theorems.hex_4b.hex_10.Thm_UpperTheory_GalS_isoRep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
open UpperTheory UpperTheory.GalS UpperTheory.GalS.Parts
open UpperTheory.GalS GlobalTheory.NRows GlobalTheory.AbsIrrConstituents Pointwise
namespace UpperTheory.GalS.Parts
theorem _root_.solution (D : D7) (t0 : SumRepresentations.tie0 D) (hO : SumRepresentations.hypO D) (a1 : SumRepresentations.adm1 D) (a2 : AutomorphicGaloisAdmissible D.nd D.naut) (a5 : SumRepresentations.adm5 D) :
    HeckeGaloisFamilyProperties D := by
  have ex : ∀ (i : D.nd.Loc) (x : D.nd.X i), ∃ ρ, SumRepresentations.At.IsHeckeGaloisQ D.nd D.naut i x ρ := fun i x => by
    obtain ⟨P, hP⟩ := D.naut.pt_surj i x
    obtain ⟨Pa, hPa⟩ := a1 i P
    obtain ⟨ρ, hc, hs, hw, -⟩ := isoRep D t0 a2 i P Pa hPa
    exact ⟨ρ, heckeQ D i x P Pa hP hPa ρ hc hs hw⟩
  have lg := lgc D t0 a2 a5
  intro i
  have exq : ∃ rq : D.nd.X i → (G D.host.E D.nd.Om →* GL (Fin D.R.nV) (Qbar (D.nd.l i))),
      ∀ x, SumRepresentations.At.IsHeckeGaloisQ D.nd D.naut i x (rq x) := ⟨fun x => (ex i x).choose, fun x => (ex i x).choose_spec⟩
  refine ⟨⟨exq, SumRepresentations.exists_GoodR D.nd D.naut hO i exq⟩, point_determines D a1 a5 ex lg i, fun r hr => ?_⟩
  have he := fun x => GlobalTheory.T.isHeckeGaloisQ_of_isHeckeGalois' D i x (r x) (hr x)
  have g1 : SumRepresentations.At.G1 D.nd i r := SumRepresentations.charpoly_clause_of_chebotarev D.nd a5.2.2.1 i r hr
  have gb : ResidualCharpolyIndependent D.nd i r := SumRepresentations.residual_charpoly_of_chebotarev_clause D.nd i r g1
  have cu := crys_unram_of_lgc D t0 a1 lg i r he
  refine ⟨g1, cu.1, ⟨fun hg => ?_, gb⟩, cu.2⟩
  by_cases hl : D.nd.l i ≠ D.host.g 0 ∧ D.nd.l i ≠ D.host.g 1
  · refine constituentCondition_of_hodgeJumps D t0 i r hr fun x w hw => ?_
    obtain ⟨P, hP⟩ := D.naut.pt_surj i x
    obtain ⟨Pa, hPa⟩ := a1 i P
    have h := (lg i x P Pa hP hPa _ (he x)).2 w hw (Nc.of_unr (iso_unr_l D i P Pa w hPa hw hl.1 hl.2))
    exact ⟨h.1, h.2.2⟩
  · have hL := hg.resolve_left hl
    by_cases h0 : D.nd.l i = D.host.g 0
    · exact constituentCondition_at_distinguishedPrime D a5 i 0 h0 hL r hr gb
    · exact constituentCondition_at_distinguishedPrime D a5 i 1 (by by_contra h1; exact hl ⟨h0, h1⟩) hL r hr gb
end UpperTheory.GalS.Parts
