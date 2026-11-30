-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame.locAt_locAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:21:31.755331+00:00
-- url     : https://prove2.me/submissions/adc21cb1-a369-4e4b-a2b9-ffec1777e03a

import Definitions.hex_07.hex_11.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PlaceEqOneOfNotMem
import Definitions.hex_28.hex_60.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GluedLatticeLocalization
import Theorems.hex_c1.hex_14.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LocFrame_le_locAt
import Theorems.hex_66.hex_11.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LocFrame_mem_locAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix IsDedekindDomain
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
variable {L : Type} [Field L] [NumberField L] {n : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
theorem _root_.solution {W : Type} [AddCommGroup W] [Module (𝓞 L) W] (v : FinitePlace L)
    (A : Submodule (𝓞 L) W) : locAt v (locAt v A) = locAt v A := by
  refine le_antisymm (fun x hx => ?_) (le_locAt v _)
  obtain ⟨s, hs, h⟩ := mem_locAt.1 hx
  obtain ⟨t, ht, h'⟩ := mem_locAt.1 h
  refine mem_locAt.2 ⟨t * s, fun hm => (v.maximalIdeal.isPrime.mem_or_mem hm).elim ht hs, ?_⟩
  rwa [mul_smul]
end GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
