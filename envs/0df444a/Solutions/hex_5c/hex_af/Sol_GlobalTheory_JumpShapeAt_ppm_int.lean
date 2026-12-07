-- Prove2me | solution 1 for GlobalTheory.JumpShapeAt.ppm_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:11:15.374043+00:00
-- url     : https://prove2.me/submissions/7cb6972f-df39-4e2b-bee6-7cc79feb5a1d

import Definitions.hex_ca.hex_39.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoAndThreeForFamily
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_e5.hex_a3.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_JointConditionTameBound
import Definitions.hex_80.hex_ca.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CrysOnCond
import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_44.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseSizes
import Definitions.hex_6a.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChiOneAwayFromType
import Definitions.hex_bc.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineLocalCoefficients
import Definitions.hex_c8.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StatementJAll
import Definitions.hex_cb.hex_61.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JumpSetDistinctOfRealPlaceFacts
import Definitions.hex_fa.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLetterOfLocalEmbedding
import Definitions.hex_e9.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSplitPlacesDeclarationSplitRowPrime
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SignsAndJumpSetsAtTypePrime
import Definitions.hex_6f.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmG2TwistSetup
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
open GlobalTheory GlobalTheory.JumpShapeAt
open Classical
namespace GlobalTheory.JumpShapeAt
theorem _root_.solution (D : D7) (hd : AdmissibleParameterJ.AdmDict D) (i : D.nd.Loc)
    (τ₀ : D.host.E →+* Qbar (D.nd.l i)) (g : D.R.GG) (ρ : D.what₂.Tau)
    (h : AdmissibleParameterJ.ReadAt D i τ₀ g ρ) : ∀ p ∈ AdmissibleParameterJ.PPm D (D.nd.j i) ρ, ∃ n : ℤ, p = n := by
  obtain ⟨ep', hd⟩ := hd
  obtain ⟨sg, cτ, hs1, hs2, hmap, -⟩ := hd i τ₀ g ρ h
  have hsg : sg * sg = 1 := by
    by_cases hT : AdmissibleParameterJ.TypeU D ep' g
    · rw [hs1 hT]; norm_num
    · rw [hs2 hT]; norm_num
  intro p hp
  have hm : sg * p + cτ ∈ (D.naut.locAutHodgeTateWeightsLevelZero i τ₀).map (fun n : ℤ => (n : ℚ)) := by
    rw [hmap]; exact Multiset.mem_map_of_mem _ hp
  obtain ⟨n, -, hn⟩ := Multiset.mem_map.1 hm
  refine ⟨sg.num * (n - cτ), ?_⟩
  have hden : sg = (sg.num : ℚ) := by
    by_cases hT : AdmissibleParameterJ.TypeU D ep' g
    · rw [hs1 hT]; rfl
    · rw [hs2 hT]; rfl
  push_cast
  rw [← hden, hn]
  calc p = (sg * sg) * p := by rw [hsg, one_mul]
    _ = sg * (sg * p + cτ - cτ) := by ring
end GlobalTheory.JumpShapeAt
