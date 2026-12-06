-- Prove2me | solution 1 for GlobalTheory.ThK.DblKer.RatPair.blk_mem_ratU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:38:49.402184+00:00
-- url     : https://prove2.me/submissions/e2a847e4-e153-491d-b78c-8c825064710a

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Definitions.hex_ba.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFamOfContinuousAt
import Definitions.hex_d0.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalEmbeddingPreservesRationalPoints
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val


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
open GlobalTheory.Doubling GlobalTheory.ThK.DblKer
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.DblKer GlobalTheory.ThK.DblKer.RatPair
namespace GlobalTheory.ThK.DblKer.RatPair
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ) (W : Spc F E n) (W₂ : Spc F E (n + n)), W₂.J = dblGram finSumFinEquiv W.J →
    ∀ i : UA σ W.J × UA σ W.J →* UA σ W₂.J, (∀ h h', mat (i (h, h')) = blkMat finSumFinEquiv (mat h) (mat h')) →
    ∀ γ ∈ ratU σ W.J, ∀ γ' ∈ ratU σ W.J, i (γ, γ') ∈ ratU σ W₂.J := by
  intro F E _ _ _ _ _ σ n W W₂ _ i hi γ hγ γ' hγ'
  rw [ratU, Subgroup.mem_subgroupOf] at hγ hγ' ⊢
  obtain ⟨A, hA⟩ := hγ
  obtain ⟨A', hA'⟩ := hγ'
  refine ⟨blkGL finSumFinEquiv (A, A'), Units.ext ?_⟩
  change (blkMat finSumFinEquiv A.1 A'.1).map _ = mat (i (γ, γ'))
  rw [hi, blkMat_map _ _ (map_zero _)]
  have h1 : (A.1).map (inclR (F := F) (E := E) (AF F)) = mat γ := congrArg Units.val hA
  have h2 : (A'.1).map (inclR (F := F) (E := E) (AF F)) = mat γ' := congrArg Units.val hA'
  rw [h1, h2]
end GlobalTheory.ThK.DblKer.RatPair
