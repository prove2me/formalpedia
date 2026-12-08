-- Prove2me | solution 1 for Formalism.L2.Col.GFamS.Ev.opOn_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T02:01:16.057368+00:00
-- url     : https://prove2.me/submissions/bb329919-4135-4605-bcea-ac24719d6838

import Mathlib
import Definitions.hex_a9.hex_8a.Def_Formalism_LocalToGlobal_Columns_GFamEv
import Definitions.hex_97.hex_da.Def_Formalism_LocalToGlobal_Columns_GFamSH
import Definitions.hex_c9.hex_ba.Def_Formalism_LocalToGlobal_Columns_GFamSEv
import Theorems.hex_e5.hex_d4.Thm_Formalism_L2_Col_GFamS_Ev_atPt_eq
import Theorems.hex_34.hex_ae.Thm_Formalism_L2_Col_GFam_Ev_atPt_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Forms
open Formalism.L2.Col.GFamS
variable {K : Type} [Field K] [NumberField K] [StarRing K]
open Formalism.L2.Col.GFamS.Ev
variable {F : GFamS K} {σ : K →+* ℂ} (E : F.Ev σ)
namespace Formalism.L2.Col.GFamS.Ev
theorem _root_.solution (hf : F.Free) : E.opOn (fun p => p) = LinearMap.id := by
  ext Φ c : 2
  obtain ⟨b, c⟩ := c
  show E.atPt ⟨b, (F.sec b).rep c⟩ Φ = Φ ⟨b, c⟩
  rw [E.atPt_eq hf Φ b _ c 1 (one_smul _ _), map_one]
  rfl
end Formalism.L2.Col.GFamS.Ev
