-- Prove2me | solution 1 for GlobalTheory.EqCovol.Transport.cong_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T01:11:29.674563+00:00
-- url     : https://prove2.me/submissions/204f8409-119f-4347-8c8c-c4035d49b721

import Mathlib
import Definitions.hex_38.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FirstIndexEqOfUnfolded
import Definitions.hex_f3.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualTr
import Definitions.hex_b9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovolumeEqOfRealUnitaryConj
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_8c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LandherrStOfHasseNormSt
import Definitions.hex_88.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasseNormTheoremQuadraticExtension
import Definitions.hex_8b.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTransportSelfDualDataOneHermitianSpace
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_e7.hex_f8.Thm_GlobalTheory_ObjDescent_exists_congr
import Theorems.hex_19.hex_08.Thm_GlobalTheory_PerfectPairing_Val_exists
import Theorems.hex_7e.hex_62.Thm_GlobalTheory_SecRingIso_FnCorresp_exists
import Theorems.hex_22.hex_32.Thm_GlobalTheory_UU_TowerEx_exists_congr
import Theorems.hex_48.hex_b4.Thm_GlobalTheory_ZH_SecValue_ValM_exists
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped ENNReal Matrix nonZeroDivisors
open GlobalTheory GlobalTheory.EqCovol GlobalTheory.EqCovol.Transport
open GlobalTheory.CovolConj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
omit [IsCMField E] [NumberField E]
namespace GlobalTheory.EqCovol.Transport
theorem _root_.solution (P γ : GL (Fin r) E) (Λ Λ' : Submodule (𝓞 E) (Fin r → E)) (n : ℕ) :
    (∀ x ∈ latMap P Λ', ∃ y ∈ latMap P Λ, γ.1 *ᵥ x - x = n • y) ↔
      ∀ x ∈ Λ', ∃ y ∈ Λ, (P⁻¹ * γ * P).1 *ᵥ x - x = n • y := by
  rw [(mulVec_surj P).forall]
  refine forall_congr' fun x => imp_congr (mem_latMap P _ x) ?_
  rw [(mulVec_surj P).exists]
  refine exists_congr fun y => and_congr (mem_latMap P _ y) ?_
  rw [conj_mulVec, ← Matrix.mulVec_sub, ← Matrix.mulVec_smul]
  exact ⟨mulVec_inj P, fun h => by rw [h]⟩
end GlobalTheory.EqCovol.Transport
