-- Prove2me | solution 1 for GlobalTheory.LvT.Built.ValLat.mem_VV_of_locP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:44:14.830727+00:00
-- url     : https://prove2.me/submissions/00ea5dd6-bb5c-4b88-98a2-2e1b113905c4

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_04.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ConjugatePrimeBoundPointKernelOfCoefficientKerne
import Definitions.hex_4c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvTrKEmbGLApply
import Definitions.hex_30.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TilLatticesOfLevel
import Definitions.hex_9b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PlacesOverConjPrimes
import Definitions.hex_d5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmulMemLocPOfVal
import Definitions.hex_28.hex_ac.Def_Formalism_LocalToGlobal_Columns_BtExistsSmulLeOfFg
import Definitions.hex_71.hex_9f.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_BaseCh
import Definitions.hex_07.hex_55.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairBDual
import Definitions.hex_76.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemClosureIff
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_44.hex_78.Thm_Formalism_GradedWeylDivisibility_weylLeDual
import Theorems.hex_3c.hex_5a.Thm_Formalism_L2_Col_CoordAt_zero
import Theorems.hex_78.hex_e0.Thm_Formalism_L2_Col_FunAt_zero
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_a5.hex_0f.Thm_Formalism_L2_Col_map_mem_weyl
import Theorems.hex_98.hex_a2.Thm_Formalism_L2_DIV_lc_mem_locP
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_ac.hex_fa.Thm_Formalism_PairingDivisionLocalBalance_GeV_add
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_37.hex_45.Thm_GlobalTheory_JetOpWeylLat_delStd_le_span
import Theorems.hex_73.hex_d2.Thm_GlobalTheory_LiftTypePrime_natW_anti
import Theorems.hex_48.hex_38.Thm_GlobalTheory_TestLat_WeylLocal_map_mem_weyl
import Theorems.hex_cc.hex_c9.Thm_GlobalTheory_WeylRowAll_map_mem_weyl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.ValLat
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem.Col2
open Formalism.MainNotions.product_first_zeroth_parts (Ow blk IntSpan)
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}
namespace GlobalTheory.LvT.Built.ValLat
theorem _root_.solution (lam : ι → DomWeight n) (w : HeightOneSpectrum (𝓞 K)) {z : Pol K ι n}
    (hz : z ∈ localization₂ w.asIdeal (delStd K lam)) : z ∈ Formalism.L2.DIV.VV K lam := by
  obtain ⟨s, hs, hz⟩ := (lc_mem_locP w _ _).1 hz
  have h1 : ∀ y ∈ delStd K lam, y ∈ Formalism.L2.DIV.VV K lam := by
    intro y hy
    have hy' := GlobalTheory.JetOpWeylLat.delStd_le_span lam hy
    clear hy
    induction hy' using Submodule.span_induction with
    | mem q hq =>
      obtain ⟨f, hf, rfl⟩ := hq
      exact Submodule.subset_span ⟨_, fun τ => Formalism.GradedWeylDivisibility.weylLeDual K n n le_rfl _ (natW_anti (lam τ))
        (GlobalTheory.WeylRowAll.map_mem_weyl (Int.castRingHom K) _ _ _ (hf τ)), rfl⟩
    | zero => exact zero_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | smul c a _ ha => rw [← algebraMap_smul K c a]; exact Submodule.smul_mem _ _ ha
  have hs0 : algebraMap (𝓞 K) K s ≠ 0 := by
    rw [Ne, FaithfulSMul.algebraMap_eq_zero_iff]
    rintro rfl
    exact hs (zero_mem _)
  have := (Formalism.L2.DIV.VV K lam).smul_mem (algebraMap (𝓞 K) K s)⁻¹ (h1 _ hz)
  rwa [← algebraMap_smul K s z, smul_smul, inv_mul_cancel₀ hs0, one_smul] at this
end GlobalTheory.LvT.Built.ValLat
