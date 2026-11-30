-- Prove2me | solution 1 for Formalism.L2.SG.Pf.admitted.AdmissibleVectors.dS_lin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:20:35.098058+00:00
-- url     : https://prove2.me/submissions/dd1fe829-689b-4dfc-ab3e-10c93e3a1302

import Definitions.hex_48.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_CompactDerivativesBounded
import Definitions.hex_35.hex_4e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_SmoothGeneratorAverages_HasDerivAtDS
import Theorems.hex_4a.hex_8d.Thm_Formalism_L2_SG_Pf_admitted_AdmissibleVectors_inG_gen
import Theorems.hex_b5.hex_e1.Thm_Formalism_L2_SG_Pf_admitted_AdmissibleVectors_inG_comb
import Theorems.hex_c8.hex_9c.Thm_P2M_Formalism_L2_SG_Pf_admitted_AdmissibleVectors_vec_smul__ee27559586c7
import Theorems.hex_b0.hex_db.Thm_P2M_Formalism_L2_SG_Pf_admitted_AdmissibleVectors_vec_sum__c5babbf2d26a
import Theorems.hex_55.hex_4c.Thm_Formalism_L2_SG_Pf_admitted_AdmissibleVectors_der_comb
import Theorems.hex_c3.hex_fe.Thm_Formalism_L2_SG_Pf_admitted_AdmissibleVectors_dS_vec
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_ae.hex_7c.Thm_Formalism_MainNotions_BridgeCPX_test_der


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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.admitted
open Formalism.MainNotions.S Formalism.REAL Formalism.MainNotions.BridgeCPX
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.L2.SG.Pf.admitted.AdmissibleVectors
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace Formalism.L2.SG.Pf.admitted.AdmissibleVectors
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) (w : H) (z : Fin n × Fin n → ℝ) {v : H} (hv : v ∈ Vsub ε hσ w) :
    dS σ (∑ p, ((z p : ℝ) : ℂ) • gen ε p) v = ∑ p, ((z p : ℝ) : ℂ) • dS σ (gen ε p) v := by
  obtain ⟨Φ, hΦ, rfl⟩ := hv
  rw [dS_vec hσ w hΦ (inG_comb z), der_comb, vec_sum' hσ w _ _ (fun p => test_smul _ (test_der hΦ _))]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [vec_smul', dS_vec hσ w hΦ (inG_gen p)]
end Formalism.L2.SG.Pf.admitted.AdmissibleVectors
