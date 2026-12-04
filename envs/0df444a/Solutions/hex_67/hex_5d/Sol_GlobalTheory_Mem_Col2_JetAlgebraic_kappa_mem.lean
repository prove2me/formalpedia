-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.JetAlgebraic.kappa_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:22:02.553872+00:00
-- url     : https://prove2.me/submissions/9fcfbd08-2d30-4cc5-ad60-49c3980c315d

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_a4.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinAlgOfFinite
import Definitions.hex_dd.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsWeilOThZeroTriv
import Definitions.hex_f3.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanRangeEmb4EqTop
import Definitions.hex_1d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoefInTranslate
import Definitions.hex_9a.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraicTaylorTorsionTranslateEvenTheta
import Definitions.hex_0e.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaTaylorCoeffAlgebraicAndConjugate
import Definitions.hex_8a.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetIndicatorThetaTorsionTranslates
import Definitions.hex_90.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivAtZeroReindexEqTaylorCoefficient
import Definitions.hex_03.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VacuumEntireAndNormalizedJetsAlgebraic
import Theorems.hex_0d.hex_df.Thm_Formalism_LT_TorsProof_one_mem
import Theorems.hex_e6.hex_34.Thm_GlobalTheory_JetConj_JetRel_of_pow
import Theorems.hex_08.hex_2f.Thm_GlobalTheory_ThetaAlgebraic_hom_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.JetAlgebraic
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 Formalism.L2.Ker GlobalTheory.ThetaAlgebraic Formalism.L2.Th1 GlobalTheory.Mem.Col2 Classical
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ)
namespace GlobalTheory.Mem.Col2.JetAlgebraic
theorem _root_.solution : B.kappa ∈ Qbar := by
  have hrt : ∀ q : {p : ℕ // p.Prime ∧ SplitK D p}, B.kc.rt q ∈ Qbar := by
    intro q
    refine mem_algebraicClosure_iff.2 (IsAlgebraic.of_pow (n := 2 * classNumber D.host.K)
      (Nat.mul_pos two_pos (Nat.pos_of_ne_zero (classNumber_ne_zero _))) (mem_algebraicClosure_iff.1 ?_))
    rw [B.kc.rt_pow q.1 q.2.1 q.2.2]
    exact div_mem (hom_mem _ _) (hom_mem _ _)
  exact finprod_induction (fun x => x ∈ Qbar) (one_mem _) (fun x y hx hy => mul_mem hx hy) fun q => zpow_mem (hrt q) _
end GlobalTheory.Mem.Col2.JetAlgebraic
