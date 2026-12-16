-- Prove2me | solution 1 for GlobalTheory.CuspBlock.exists_blockStart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:44:57.286425+00:00
-- url     : https://prove2.me/submissions/5645ccf9-952b-4230-a78c-92bca1e2cddf

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_99.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsGenericIffIsGenericFor_8a4406ca3ef79c9c
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittRankLeSkewSignature
import Definitions.hex_3b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSplitChartSplitChart
import Definitions.hex_ca.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureFundDomLtTop
import Definitions.hex_77.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripSizesSum
import Definitions.hex_43.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolDataSoExistsBlockSplittingStatement
import Definitions.hex_bd.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameLocalLanglandsUnitaryStatement
import Definitions.hex_8f.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetInducedCharFiltrationStatement
import Definitions.hex_c0.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSubquotientTransport
import Definitions.hex_40.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralRationalFrameExpansion
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
  GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability GlobalTheory.CuspBlock GlobalTheory.LFun.SplitTie
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CuspBlock
namespace GlobalTheory.CuspBlock
theorem _root_.solution {r : ℕ} (S : Finset (Fin r)) (i : Fin r) :
    ∃ l : ℕ, l ≤ i.val ∧ (l = 0 ∨ ∃ p ∈ S, p.val + 1 = l) ∧ ∀ j ∈ S, j < i → j.val + 1 ≤ l := by
  classical
  by_cases hP : (S.filter (· < i)).Nonempty
  · have hm := Finset.mem_filter.1 (Finset.max'_mem _ hP)
    refine ⟨((S.filter (· < i)).max' hP).val + 1, hm.2, Or.inr ⟨_, hm.1, rfl⟩, fun j hj hji => ?_⟩
    have := Finset.le_max' (S.filter (· < i)) j (Finset.mem_filter.2 ⟨hj, hji⟩)
    exact Nat.succ_le_succ this
  · exact ⟨0, Nat.zero_le _, Or.inl rfl, fun j hj hji => absurd ⟨j, (Finset.mem_filter.2 ⟨hj, hji⟩ : j ∈ S.filter (· < i))⟩ hP⟩
end GlobalTheory.CuspBlock
