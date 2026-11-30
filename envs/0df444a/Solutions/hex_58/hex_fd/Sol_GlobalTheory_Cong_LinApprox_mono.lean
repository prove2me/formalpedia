-- Prove2me | solution 1 for GlobalTheory.Cong.LinApprox.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T21:27:32.303869+00:00
-- url     : https://prove2.me/submissions/bf17fb3c-d567-41b5-a2a2-9d790fe2299d

import Mathlib
import Definitions.hex_a7.hex_58.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormAevalSubLe
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cong
variable {k : Type} [NormedField k]
namespace GlobalTheory.Cong
namespace LinApprox
theorem _root_.solution {Γ : Type} [Group Γ] {a : ℕ} {r : Γ →* GL (Fin a) k} {C D : Set (Γ →* GL (Fin a) k)}
    (h : LinApprox r C) (hCD : C ⊆ D) : LinApprox r D := fun ε hε => by
  obtain ⟨s, c, hs, hP⟩ := h ε hε
  exact ⟨s, c, hs.trans hCD, hP⟩
end LinApprox
end GlobalTheory.Cong
