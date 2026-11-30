-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.BR.bridgeChiOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:16:49.27663+00:00
-- url     : https://prove2.me/submissions/59bb8250-43b4-45e7-9673-ca83f1b1f6e5

import Definitions.hex_fe.hex_72.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_StatBridgeChiOne
import Definitions.hex_3a.hex_61.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_KeyMul
import Definitions.hex_3d.hex_cd.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_LiftBound
import Definitions.hex_8f.hex_c9.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_YGenCongr
import Definitions.hex_00.hex_c4.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_Bridge
import Theorems.hex_2e.hex_80.Thm_Formalism_RepresentationBoundsCohomology_BR_colChiOne
import Theorems.hex_10.hex_dc.Thm_Formalism_RepresentationBoundsCohomology_BR_qPlace
import Theorems.hex_45.hex_b5.Thm_Formalism_RepresentationBoundsCohomology_BR_rowTB
import Theorems.hex_b5.hex_19.Thm_Formalism_RepresentationBoundsCohomology_BR_unrOutside
import Theorems.hex_61.hex_1e.Thm_Formalism_RepresentationBoundsCohomology_BR_unrS


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.BR
open Formalism.NG
namespace Formalism.RepresentationBoundsCohomology.BR
theorem _root_.solution : StatBridgeChiOne := by
  intro O _ _ _ A T' G _ _ _ _ _ M _ _ _ _ _ r χ E e₁ δ δO ι _ _ colIdx D j e' Kc k0 ℓ cB what₂ qs
    deg cT s HcG Hc F Vo VS Io IS I γ ζ ζO n u hu he₁ hE hδ hk huI huF hFc hIn
  obtain ⟨hrow, hq, hcont, hres, hG4, hG5, hsel⟩ := hIn
  refine ⟨fun l => ?_, F, (HcG ⊓ (⨅ v, unrH1 _ (Io v)) ⊓ ⨅ v, unrH1 _ (IS v)),
    ?_, ?_, ?_, ?_, hsel⟩
  · obtain ⟨g, hg, hg1⟩ := huF l
    exact ⟨g, hg, 1, isUnit_one, fun m => by rw [hk l g hg m, hg1]⟩
  · intro w hw
    obtain ⟨h1, h2, h3, h4⟩ := hrow w hw
    exact rowTB O A T' G M r χ E e₁ δ ι (fun l => D (colIdx l)) (fun l => j (colIdx l)) Kc k0 (D w) ℓ (cT w) cB (deg w) (Hc w) (F w) h1 h2
      (fun φ => hres w hw (hcont φ)) h3 h4
  · intro w hw
    obtain ⟨hF, a1, a2, a3, a4, a5, a6⟩ := hq w hw
    obtain ⟨-, B, b1, b2, b3⟩ := qPlace O A T' G M r χ E e₁ δ ι (fun l => D (colIdx l)) (fun l => j (colIdx l)) Kc k0 (D w) (I w) (γ w) (ζ w)
      (ζO w) (n w) a1 a2 a3 a4 a5 a6
    exact ⟨B, hF ▸ b1, by rw [hF]; exact b2, b3⟩
  · intro w hw h
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hw
    exact hFc l ((colChiOne O A T' G M r χ E e₁ δ δO ι (fun l => D (colIdx l)) (fun l => j (colIdx l)) Kc k0 ℓ (fun l => e' (colIdx l)) u
      hu he₁ hE hδ hk h l).2.2 (I (colIdx l)) (huI l))
  · intro h
    exact ⟨⟨hcont h, (Submodule.mem_iInf _).2 fun v =>
      (unrOutside O A T' G M r χ E e₁ δ ι (fun l => D (colIdx l)) (fun l => j (colIdx l)) Kc k0 (Io v) (hG4 v)).2 h⟩,
      (Submodule.mem_iInf _).2 fun v =>
      (unrS O A T' G M r χ E e₁ δ ι (fun l => D (colIdx l)) (fun l => j (colIdx l)) Kc k0 (IS v) (hG5 v) h).2⟩
end Formalism.RepresentationBoundsCohomology.BR
