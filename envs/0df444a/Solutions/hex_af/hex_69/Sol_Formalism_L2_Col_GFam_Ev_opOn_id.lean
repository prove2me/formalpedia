-- Prove2me | solution 1 for Formalism.L2.Col.GFam.Ev.opOn_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T00:49:14.297551+00:00
-- url     : https://prove2.me/submissions/f98b38b6-bba0-47fb-a668-e89f15b050b8

import Mathlib
import Definitions.hex_78.hex_93.Def_Formalism_LocalToGlobal_Columns_Record
import Definitions.hex_ab.hex_35.Def_Formalism_LocalToGlobal_Columns_FiniteDimensionalForms
import Definitions.hex_a9.hex_8a.Def_Formalism_LocalToGlobal_Columns_GFamEv
import Theorems.hex_34.hex_ae.Thm_Formalism_L2_Col_GFam_Ev_atPt_eq
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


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
open Formalism.L2.Col.GFam
variable {K : Type} [Field K] [NumberField K] [StarRing K]
open Formalism.L2.Col.GFam.Ev
variable {F : GFam K} {σ : K →+* ℂ} (E : F.Ev σ)
namespace Formalism.L2.Col.GFam.Ev
theorem _root_.solution (hf : F.Free) : E.opOn (fun p => p) = LinearMap.id := by
  ext Φ c : 2
  obtain ⟨b, c⟩ := c
  show E.atPt ⟨b, (F.mem b).outSec.rep c⟩ Φ = Φ ⟨b, c⟩
  rw [E.atPt_eq hf Φ b _ c 1 (one_smul _ _), map_one]
  rfl
end Formalism.L2.Col.GFam.Ev
