-- Prove2me | solution 1 for GlobalTheory.PhiGam.Sat.linearIndependent_phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:12:06.330127+00:00
-- url     : https://prove2.me/submissions/ec948b97-98b2-4075-83bd-191a00f9c211

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_32.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLatComap
import Definitions.hex_57.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIndepSpan
import Definitions.hex_1b.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsMore
import Definitions.hex_b9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiGammaModuleSaturationTheorem
import Theorems.hex_8b.hex_4f.Thm_P2M_GlobalTheory_PhiGam_ModPG_linearIndependent___5ce28352564c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PhiGam
open scoped LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.Sat
variable {k : Type} [Field k]
variable {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k V] {l n : ℕ} {R : RingPG k l}
namespace GlobalTheory.PhiGam.Sat
theorem _root_.solution (D : ModPG R n V) (i : ZMod n) {ι : Type} {v : ι → V}
    (hv : LinearIndependent k⸨X⸩ v) : LinearIndependent k⸨X⸩ fun j => D.φ i (v j) := by
  have h1 := hv.linearIndepOn_id
  have h2 := D.linearIndependent_φ i (Module.Basis.extend h1)
  have h3 := h2.comp (fun j : ι => ⟨v j, h1.subset_extend _ ⟨j, rfl⟩⟩)
    (fun a b h => hv.injective (congrArg Subtype.val h))
  convert h3 using 2 with j
  simp [Module.Basis.extend_apply_self]
end GlobalTheory.PhiGam.Sat
