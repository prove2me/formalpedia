-- Prove2me | solution 1 for GlobalTheory.SUCount.isSA_toAd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:41:54.376452+00:00
-- url     : https://prove2.me/submissions/2dff0627-a3ee-4116-bb65-ed75de89d245

import Mathlib
import Definitions.hex_26.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstMeasurableSpaceRealSU
import Definitions.hex_2a.hex_82.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__NotIsSRepsEmpty_62b898542024610c
import Definitions.hex_f9.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRepsModKM
import Definitions.hex_a7.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualLatticeRealCompletion
import Definitions.hex_e4.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCongruenceIffCompletion
import Definitions.hex_85.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsInvertibleUnitaryAdelicMatrixOfRationalUnitary
import Definitions.hex_64.hex_02.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsFundamentalDomainAndQuotMeasureEq
import Definitions.hex_f3.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SignatureUnitaryLatticeFamily
import Theorems.hex_43.hex_e2.Thm_GlobalTheory_RatUnit_isUA_ratM
import Theorems.hex_ca.hex_0e.Thm_GlobalTheory_UCls_Model_ratM_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.AdLat GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up
open scoped ENNReal
noncomputable section
open GlobalTheory GlobalTheory.SUCount
open GlobalTheory.UCls.Model GlobalTheory.SUVol.TamModel
open scoped Pointwise nonZeroDivisors TensorProduct
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.SUCount
theorem _root_.solution {G : Matrix (Fin r) (Fin r) E} {γ : GL (Fin r) E} (h : γ ∈ ratSU G) :
    IsSA G (ratM (maximalRealSubfield E) (γ : Matrix (Fin r) (Fin r) E)) :=
  ⟨GlobalTheory.RatUnit.isUA_ratM E r G _ (by rw [h.1]; exact one_ne_zero) h.2, by rw [ratM_det, h.1]; rfl⟩
end GlobalTheory.SUCount
