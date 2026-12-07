-- Prove2me | solution 1 for GlobalTheory.ThK.ConeEuler.prod_le_exp_tsum_abs_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:25:49.287474+00:00
-- url     : https://prove2.me/submissions/89760f3b-ebcb-4af8-b250-ea47f0ebe33b

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_a2.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFinsetOfEventually
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_0b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyCompFinMemIntLocAdele
import Definitions.hex_62.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousUnitAtUnitArch
import Definitions.hex_90.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleRestrictedProductHaar
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_98.hex_41.Thm_UpperTheory_Reformulated_B_Gr23_abs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB GlobalTheory.ThK.ConeEuler GlobalTheory.UnrEuler
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.ConeEuler
namespace GlobalTheory.ThK.ConeEuler
theorem _root_.solution {ι : Type} (a : ι → ℝ) (ha : ∀ x, 0 ≤ a x) (hs : Summable fun x => a x - 1)
    (S : Finset ι) : ∏ x ∈ S, a x ≤ Real.exp (∑' x, |a x - 1|) := by
  calc ∏ x ∈ S, a x ≤ ∏ x ∈ S, Real.exp |a x - 1| :=
        Finset.prod_le_prod (fun x _ => ha x) fun x _ => by
          have h1 := le_abs_self (a x - 1)
          have h2 := Real.add_one_le_exp |a x - 1|
          linarith
    _ = Real.exp (∑ x ∈ S, |a x - 1|) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (∑' x, |a x - 1|) :=
        Real.exp_le_exp.2 (hs.abs.sum_le_tsum S fun _ _ => abs_nonneg _)
end GlobalTheory.ThK.ConeEuler
