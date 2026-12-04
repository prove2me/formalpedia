-- Prove2me | solution 1 for GlobalTheory.ThetaPull.thetaGL_leviEmb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:28:56.244785+00:00
-- url     : https://prove2.me/submissions/f0253a32-0511-4c11-a0d8-a7c5ae14977c

import Mathlib
import Definitions.hex_57.hex_1e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsNormalisedOfIsDiscrete_4716b443fa233e01
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_ab.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCsdOfCharOfRes
import Definitions.hex_0c.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GlRelNegTAndQdet
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Theorems.hex_c5.hex_fc.Thm_GlobalTheory_ThetaPull_blocks_rev
import Theorems.hex_e4.hex_ae.Thm_GlobalTheory_ThetaPull_blocks_sign
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
open scoped ContDiff
open GlobalTheory GlobalTheory.ThetaPull
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a : ℕ}
variable {R : Type} [CommRing R] {d N : ℕ}
namespace GlobalTheory.ThetaPull
theorem _root_.solution (h : ∑ _ : Fin d, a = N) (c : R →+* R) (m : Fin d → GL (Fin a) R) :
    thetaGL N c (leviEmb R (stdBlocks (fun _ : Fin d => a) h) m) =
      leviEmb R (stdBlocks (fun _ : Fin d => a) h) fun b => thetaGL a c (m b.rev) := by
  ext i j
  obtain ⟨⟨b, i⟩, rfl⟩ := (stdBlocks (fun _ : Fin d => a) h).surjective i
  obtain ⟨⟨b', j⟩, rfl⟩ := (stdBlocks (fun _ : Fin d => a) h).surjective j
  rw [thetaGL_apply, blocks_rev, blocks_rev, ← map_inv]
  by_cases e : b = b'
  · subst e
    rw [leviEmb_apply_same, leviEmb_apply_same, thetaGL_apply, blocks_sign]
    rfl
  · rw [leviEmb_apply_ne _ _ _ e, leviEmb_apply_ne _ _ _ (fun e' => e (Fin.rev_injective e').symm), map_zero, mul_zero]
end GlobalTheory.ThetaPull
