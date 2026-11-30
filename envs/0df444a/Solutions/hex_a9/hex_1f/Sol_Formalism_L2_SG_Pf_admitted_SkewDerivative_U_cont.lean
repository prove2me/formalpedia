-- Prove2me | solution 1 for Formalism.L2.SG.Pf.admitted.SkewDerivative.U_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:54:15.35113+00:00
-- url     : https://prove2.me/submissions/2f94174f-d826-4b50-b349-66917ba284c5

import Definitions.hex_48.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_CompactDerivativesBounded
import Definitions.hex_60.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_SmoothGeneratorAverages_OneParamHasDerivAt
import Theorems.hex_6c.hex_57.Thm_Formalism_L2_SG_Pf_admitted_SkewDerivative_gen_inK
import Theorems.hex_b5.hex_24.Thm_Formalism_L2_SG_Pf_admitted_SkewDerivative_U_mem
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_e0.hex_a7.Thm_Formalism_REAL_group_exponential_facts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open scoped InnerProductSpace
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.admitted Formalism.L2.SG.Pf.admitted.SkewDerivative
open Formalism.MainNotions.S Formalism.REAL Formalism.MainNotions.BridgeCPX
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (hσ : IsURepOn (UJset ε) σ)
  (p : Fin n × Fin n) (hp : ε p.1 = ε p.2)
include hσ hp
namespace Formalism.L2.SG.Pf.admitted.SkewDerivative
theorem _root_.solution (v : H) : Continuous fun t : ℝ => σ (NormedSpace.exp ((t : ℂ) • gen ε p)) v := by
  have hc : Continuous fun t : ℝ => NormedSpace.exp ((t : ℂ) • gen ε p) := by
    have hE := (Formalism.REAL.group_exponential_facts n ε (gen ε p) (gen_inK p hp).1).2.2.1
    have e : (fun t : ℝ => NormedSpace.exp ((t : ℂ) • gen ε p)) =
        fun t => Formalism.REAL.toM (Formalism.REAL.expG ε (gen ε p) t) := by
      funext t
      rw [Formalism.REAL.toM_expG ε _ t (gen_inK p hp).1]
    rw [e]
    exact Units.continuous_val.comp (continuous_subtype_val.comp hE)
  exact (hσ.2.2 v).comp_continuous hc (fun t => U_mem σ hσ p hp t)
end Formalism.L2.SG.Pf.admitted.SkewDerivative
