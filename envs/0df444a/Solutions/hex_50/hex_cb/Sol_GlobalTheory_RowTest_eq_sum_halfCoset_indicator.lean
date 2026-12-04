-- Prove2me | solution 1 for GlobalTheory.RowTest.eq_sum_halfCoset_indicator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T13:54:28.500951+00:00
-- url     : https://prove2.me/submissions/477984d7-9332-4f41-b74a-86a798a611f5

import Mathlib
import Definitions.hex_07.hex_76.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_MemHalfCosetSelf
import Definitions.hex_e8.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PadOneMemSecondBlockTriangular
import Definitions.hex_75.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddNsmulResidueAssoc
import Definitions.hex_3d.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCosetExpansionExpDepth
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_9b.hex_89.Thm_GlobalTheory_RowTest_halfCoset_eq
import Theorems.hex_ec.hex_6f.Thm_GlobalTheory_RowTest_mem_halfCoset_self
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj
open Formalism.L2.Host (HChar)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri FieldCond)
open GlobalTheory GlobalTheory.RowTest
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {W : G.Weil}
variable {m n : ℕ}
namespace GlobalTheory.RowTest
theorem _root_.solution {e : AE D} {Λ : AddSubgroup (Mx D m n)} {K : ℕ} {f : Mx D m n → ℂ}
    {R : Finset (Mx D m n)} (hf1 : ∀ x, f x ≠ 0 → IsHalf e x ∧ K • x ∈ Λ)
    (hf2 : ∀ u ∈ Λ, IsHalf e u → ∀ x, f (x + K • u) = f x)
    (hR2 : ∀ x, IsHalf e x → K • x ∈ Λ → ∃ r ∈ R, x ∈ halfCoset e Λ K r)
    (hR3 : ∀ r ∈ R, ∀ r' ∈ R, r' ∈ halfCoset e Λ K r → r = r') (x : Mx D m n) :
    f x = ∑ r ∈ R, f r * (halfCoset e Λ K r).indicator (1 : Mx D m n → ℂ) x := by
  have key : ∀ r, x ∈ halfCoset e Λ K r → f r = f x := by
    rintro r ⟨u, hu, hu', rfl⟩
    exact (hf2 u hu hu' r).symm
  by_cases hx : f x = 0
  · rw [hx, eq_comm]
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hm : x ∈ halfCoset e Λ K r
    · rw [key r hm, hx, zero_mul]
    · rw [Set.indicator_of_notMem hm, mul_zero]
  · obtain ⟨r₀, hr₀, hm⟩ := hR2 x (hf1 x hx).1 (hf1 x hx).2
    rw [Finset.sum_eq_single_of_mem r₀ hr₀, Set.indicator_of_mem hm, key r₀ hm, Pi.one_apply, mul_one]
    intro r hr hne
    rw [Set.indicator_of_notMem, mul_zero]
    intro hm'
    refine hne (hR3 r hr r₀ hr₀ ?_)
    rw [(halfCoset_eq hm').symm.trans (halfCoset_eq hm)]
    exact mem_halfCoset_self _ _ _ _
end GlobalTheory.RowTest
