-- Prove2me | solution 1 for Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.J.thZeroSpans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T10:42:09.023918+00:00
-- url     : https://prove2.me/submissions/807345f3-ad8d-4757-ac06-acb9a8348d68

import Definitions.hex_7b.hex_13.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_ZeroInjectionMemFourthPower
import Definitions.hex_c3.hex_57.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_OneEntryMem
import Theorems.hex_49.hex_2a.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_J_tens_spans
import Theorems.hex_1e.hex_23.Thm_Formalism_L2_Ker_Base_areaOK
import Theorems.hex_80.hex_6c.Thm_Formalism_L2_Ker_Base_kappa_ne_zero
import Theorems.hex_fb.hex_fc.Thm_Formalism_L2_Ker_Base_lat0OK
import Theorems.hex_1f.hex_67.Thm_Formalism_L2_Ker_Base_qInt0
import Theorems.hex_21.hex_7a.Thm_Formalism_L2_Ker_Base_thMM_ne_zero
import Theorems.hex_f5.hex_c9.Thm_Formalism_L2_Ker_Base_thMM_spec
import Theorems.hex_48.hex_bd.Thm_Formalism_L2_Ker_Cd_Base_areaOK
import Theorems.hex_fb.hex_58.Thm_Formalism_L2_Ker_Cd_Base_kappa_ne_zero
import Theorems.hex_56.hex_80.Thm_Formalism_L2_Ker_Cd_Base_lat0OK
import Theorems.hex_f9.hex_8c.Thm_Formalism_L2_Ker_Cd_Base_qInt0
import Theorems.hex_08.hex_3f.Thm_Formalism_L2_Ker_Cd_Base_thMM_ne_zero
import Theorems.hex_87.hex_5f.Thm_Formalism_L2_Ker_Cd_Base_thMM_spec
import Theorems.hex_5d.hex_31.Thm_Formalism_L2_Ker_Cd_KapChoice_kappa_ne_zero
import Theorems.hex_06.hex_a8.Thm_Formalism_L2_Ker_Cd_Th_congr
import Theorems.hex_48.hex_c5.Thm_Formalism_L2_Ker_Cd_al_eq
import Theorems.hex_33.hex_34.Thm_Formalism_L2_Ker_Cd_isThM_spans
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
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd Formalism.L2.Ker.Cd.PairingIndexBounds Formalism.L2.Ker.Cd.PairingIndexBounds.Eq Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.J
open Formalism.L2.PairingIndexBounds.Eq.J Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds
open Formalism.MainNotions Formalism.L2.Th1.H Formalism.L2.Ker.Cd.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq Formalism.L2.Ker
variable {D : Car} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {B : Cd.Base D cc δ}
namespace Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.J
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
end Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.J
