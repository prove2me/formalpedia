-- Prove2me | solution 1 for GlobalTheory.InterpCurv.dbar_form_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:59:11.050773+00:00
-- url     : https://prove2.me/submissions/fe33d698-c17f-4c63-a9e4-86f3afa607f4

import Mathlib
import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_fe.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdbarFormInterpolatedHermitian
import Theorems.hex_64.hex_91.Thm_GlobalTheory_InterpCurv_del_form_const
import Theorems.hex_c4.hex_f5.Thm_GlobalTheory_HermFrame_OneFormBound_mono
import Theorems.hex_8d.hex_8c.Thm_GlobalTheory_HermFrame_TwoFormBound_mono
import Theorems.hex_23.hex_da.Thm_GlobalTheory_HermFrame_conj_form
import Theorems.hex_18.hex_a9.Thm_GlobalTheory_IsPshC2On_mono
import Theorems.hex_4c.hex_62.Thm_GlobalTheory_dbar_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.InterpCurv
variable {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq n]
namespace GlobalTheory.InterpCurv
theorem _root_.solution {H : (ι → ℂ) → Matrix n n ℂ} {z : ι → ℂ} (h : MContDiffAt 1 H z)
    (hh : ∀ᶠ x in 𝓝 z, (H x).IsHermitian) (hu : IsUnit (H z).det) (ξ : ι → ℂ) (v : n → ℂ) :
    dbar (fun x => form (H x) v v) z ξ = form (H z) v (conn H z ξ *ᵥ v) := by
  have he : (fun x => form (H x) v v) =ᶠ[𝓝 z] fun x => starRingEnd ℂ (form (H x) v v) :=
    hh.mono fun x hx => (conj_form hx v v).symm
  rw [dbar_congr he, dbar_conj, del_form_const h hu, conj_form hh.self_of_nhds]
end GlobalTheory.InterpCurv
