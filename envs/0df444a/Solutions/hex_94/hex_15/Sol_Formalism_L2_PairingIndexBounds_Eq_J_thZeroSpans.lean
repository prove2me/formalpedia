-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.J.thZeroSpans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T02:45:26.017578+00:00
-- url     : https://prove2.me/submissions/0dbdfda9-57c2-4f33-bfaf-72aa57e2b305

import Definitions.hex_8e.hex_48.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_ZeroInjectionMemFourthPower
import Definitions.hex_8e.hex_b2.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_OneEntryMem
import Theorems.hex_7d.hex_cd.Thm_Formalism_L2_PairingIndexBounds_Eq_J_tens_spans
import Theorems.hex_1e.hex_23.Thm_Formalism_L2_Ker_Base_areaOK
import Theorems.hex_80.hex_6c.Thm_Formalism_L2_Ker_Base_kappa_ne_zero
import Theorems.hex_fb.hex_fc.Thm_Formalism_L2_Ker_Base_lat0OK
import Theorems.hex_1f.hex_67.Thm_Formalism_L2_Ker_Base_qInt0
import Theorems.hex_21.hex_7a.Thm_Formalism_L2_Ker_Base_thMM_ne_zero
import Theorems.hex_f5.hex_c9.Thm_Formalism_L2_Ker_Base_thMM_spec
import Theorems.hex_1f.hex_a2.Thm_Formalism_L2_Ker_KapChoice_kappa_ne_zero
import Theorems.hex_9d.hex_51.Thm_Formalism_L2_Ker_Th_congr
import Theorems.hex_fb.hex_9d.Thm_Formalism_L2_Ker_al_eq
import Theorems.hex_8b.hex_ec.Thm_Formalism_L2_Ker_isThM_spans
import Theorems.hex_ab.hex_87.Thm_Formalism_MainNotions_KernelEntryData_al_eq
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.J
open Formalism.MainNotions Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Eq Formalism.L2.Ker
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {B : Ker.Base D cc δ}
namespace Formalism.L2.PairingIndexBounds.Eq.J
theorem _root_.solution (hS : B.StdOK) (N N' : ℕ) : B.ThZeroSpans N N' := by
  intro F hF
  have e : TaylorLogMetric.area (TaylorLogMetric.lamOf D cc δ) = Formalism.L2.Th1.F.area B.L := B.areaOK
  have h0' : TaylorLogMetric.La D B.tor (StandardLatticesGL3.stdL D N) (StandardLatticesGL3.stdL D N') = powLat B.lamM N N' := B.lat0OK N N'
  have h1 : F ∈ Formalism.L2.Th1.H.Th (formV (TaylorLogMetric.area (TaylorLogMetric.lamOf D cc δ)) D.what₂.Tau N N')
      (alphaQ B.cq (formV (TaylorLogMetric.area (TaylorLogMetric.lamOf D cc δ)) D.what₂.Tau N N'))
      (TaylorLogMetric.La D B.tor (StandardLatticesGL3.stdL D N) (StandardLatticesGL3.stdL D N')) := by
    refine Th_congr _ _ _ _ (fun x hx => ?_) hF
    obtain ⟨m, hm⟩ := B.qInt0 hS N N' x hx
    exact al_eq D B.tor x m hm
  rw [e, h0'] at h1
  exact tens_spans B.cq B.L B.lamM (B.thMM_ne_zero hS)
    (isThM_spans _ _ _ _ _ _ hS B.kappa_ne_zero (B.thMM_spec hS)) N N' F h1
end Formalism.L2.PairingIndexBounds.Eq.J
