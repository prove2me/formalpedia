-- Prove2me | solution 1 for GlobalTheory.ThetaIntegrand.thetaIntegrandIntegrable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:40:31.99849+00:00
-- url     : https://prove2.me/submissions/acc8b20a-9d98-4a16-9b71-cf94adc95b74

import Mathlib
import Definitions.hex_4a.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PinnedIntegrability
import Definitions.hex_75.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundUnitary
import Definitions.hex_30.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegrandIntegrable
import Theorems.hex_c2.hex_40.Thm_GlobalTheory_ThetaIntegrand_integrableOn_form
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct Topology ComplexOrder
open GlobalTheory GlobalTheory.ThetaIntegrand
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.ThetaIntegrand
theorem _root_.solution : GlobalTheory.IndefiniteRowSideFullHecke.PinnedIntegrability.ThetaIntegrandIntegrable := by
  intro D G _ _ Pl0 T A Ks _ _ _ R hR i t f hf e g
  obtain ⟨x, hf⟩ := hf
  have hx : (R.HV i t).e x ∈ Bridge.AdForms (Bridge.ratF (Vc D i)) (R.cV i).coef.ρ
      (levEnv _ (R.βV i) (R.datVt i t)).J (levEnv _ (R.βV i) (R.datVt i t)).χ :=
    (hR.HV i t).2.1.le (LinearMap.mem_range_self _ x)
  have hf' : f = (R.cV i).ext ((R.HV i t).e x) := hf.symm
  have key := integrableOn_form (hR.ωP i t) (D.sp.V_sig _) (hR.vpos i) (R.cV i) (hR.cV i) (R.βV i) (R.datVt i t) hx
    (pureTensorO R.ψ R.θ (Vc D i) (Wc D i) (fun _ => 1) (cart (R.MW i (sg0 D A))) (R.BV i) (onb (R.MW i (sg0 D A)))
      (R.vP i t)) (hR.pt_theta i t) (R.ioP i e) (hR.νV i t) g
  rw [← hf'] at key
  exact key
end GlobalTheory.ThetaIntegrand
