-- Prove2me | solution 1 for GlobalTheory.DefSkewStab.blkMat_mulVec_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:40:44.970739+00:00
-- url     : https://prove2.me/submissions/0878e18b-24bc-4c81-9725-0a225134aeda

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Definitions.hex_ba.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFamOfContinuousAt
import Definitions.hex_94.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenStabOfDefinite
import Definitions.hex_a4.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactSupersetStab
import Definitions.hex_f3.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedAdelicLatticeClosure
import Definitions.hex_4b.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingEmbeddingSkewHermitian
import Theorems.hex_8b.hex_12.Thm_GlobalTheory_DefSkewStab_mem_latHat_sum
import Theorems.hex_1b.hex_9b.Thm_GlobalTheory_Doubling_blkMat_mulVec
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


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
open GlobalTheory GlobalTheory.DefSkewStab
open GlobalTheory.DefiniteStab
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.DefSkewStab
theorem _root_.solution {n : ℕ} {W : Spc F E n} {W₂ : Spc F E (n + n)} (hL : W₂.L = sumLat finSumFinEquiv W.L W.L)
    {A : Matrix (Fin n) (Fin n) (AE F E)} (hA : ∀ z ∈ latHat W, A *ᵥ z ∈ latHat W) {z : Fin (n + n) → AE F E}
    (hz : z ∈ latHat W₂) : blkMat finSumFinEquiv A 1 *ᵥ z ∈ latHat W₂ := by
  rw [← pairVec_eta finSumFinEquiv z] at hz ⊢
  rw [mem_latHat_sum hL] at hz
  rw [blkMat_mulVec, mem_latHat_sum hL, Matrix.one_mulVec]
  exact ⟨hA _ hz.1, hz.2⟩
end GlobalTheory.DefSkewStab
