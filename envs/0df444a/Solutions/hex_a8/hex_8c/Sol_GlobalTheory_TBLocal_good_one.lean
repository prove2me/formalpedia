-- Prove2me | solution 1 for GlobalTheory.TBLocal.good_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:05:22.932593+00:00
-- url     : https://prove2.me/submissions/2b822baa-b486-42bc-b152-96dc575d6732

import Mathlib
import Definitions.hex_ca.hex_39.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoAndThreeForFamily
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_e5.hex_a3.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_JointConditionTameBound
import Definitions.hex_80.hex_ca.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CrysOnCond
import Definitions.hex_6e.hex_fb.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_LiftingConditionOfCrystallineLift
import Definitions.hex_c9.hex_6d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocE
import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_44.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseSizes
import Definitions.hex_4f.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalBlochKatoConditionOfWachModules
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_13.hex_cf.Thm_Formalism_MainNotions_N_Ks_mono
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_f7.hex_0f.Thm_GlobalTheory_HubLoc_Ks_mono
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
open GlobalTheory GlobalTheory.TBLocal
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.TBLocal
theorem _root_.solution {K : FinExt l} {s : ℕ} {LL : FinExt l} (h : Good K s LL) (hK : K.1 ≤ Ks K 1)
    (hl : l ≠ 2) : Good K 1 LL := by
  refine ⟨le_rfl, fun h2 => absurd h2 hl, hK, ?_⟩
  intro τ x
  obtain ⟨φ, hφ⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (K := ℚ_[l])
    (L := ↥(Ks K 1)) (M := Om l) (E := Om l) τ
  have hx : (x : Om l) ∈ Ks K s := Ks_mono K h.1 x.2
  have := h.2.2.2 (φ.comp (Ks K s).val) ⟨x, hx⟩
  have e : τ x = φ (x : Om l) := by
    rw [← hφ]
    rfl
  rw [e]
  exact this
end GlobalTheory.TBLocal
