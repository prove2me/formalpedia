-- Prove2me | solution 1 for GlobalTheory.ThKSumm.exists_leftInverse
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T15:27:46.944908+00:00
-- url     : https://prove2.me/submissions/64dac154-f39b-429a-b1a6-feaf21b75e0a

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_0e.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerDoubleRestrictionStatement
import Definitions.hex_94.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerRestrictionCharacterStatement
import Definitions.hex_9a.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentQuotientUnitVolumeStatement
import Definitions.hex_c8.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerDoubleRestrictionPair
import Theorems.hex_a3.hex_2e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_mp
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_b2.hex_db.Thm_GlobalTheory_Core_Rk_MITower_ker
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.ThKSumm
namespace GlobalTheory.ThKSumm
theorem _root_.solution {E : Type} [Field E] {d d₁ : ℕ} (x y : Fin d → E) (ι : Matrix (Fin d) (Fin d₁) E)
    (hrank : d = d₁ + 2)
    (hspan : ⊤ ≤ Submodule.span E (Set.range ![x, y]) ⊔ LinearMap.range (Matrix.mulVecLin ι)) :
    ∃ Lm : Matrix (Fin d₁) (Fin d) E, Lm * ι = 1 := by
  have h1 : Module.finrank E (⊤ : Submodule E (Fin d → E)) ≤
      Module.finrank E (Submodule.span E (Set.range ![x, y])) + Module.finrank E (LinearMap.range (Matrix.mulVecLin ι)) := by
    calc Module.finrank E (⊤ : Submodule E (Fin d → E))
        ≤ Module.finrank E ↥(Submodule.span E (Set.range ![x, y]) ⊔ LinearMap.range (Matrix.mulVecLin ι)) :=
          Submodule.finrank_mono hspan
      _ ≤ _ := Submodule.finrank_add_le_finrank_add_finrank _ _
  have h2 : Module.finrank E (Submodule.span E (Set.range ![x, y])) ≤ 2 := by
    have := finrank_range_le_card (R := E) ![x, y]
    exact this
  have h3 := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin ι)
  rw [finrank_top, Module.finrank_fin_fun] at h1
  rw [Module.finrank_fin_fun] at h3
  have hk : Module.finrank E (LinearMap.ker (Matrix.mulVecLin ι)) = 0 := by omega
  have hker : LinearMap.ker (Matrix.mulVecLin ι) = ⊥ := Submodule.finrank_eq_zero.mp hk
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ hker
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  have := congrArg LinearMap.toMatrix' hg
  rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id, ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin'] at this
end GlobalTheory.ThKSumm
