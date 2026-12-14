-- Prove2me | solution 1 for P2M_GlobalTheory_DatTransport_mem_localization_of_smul_mem__c268248f57f0
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T07:45:20.501387+00:00
-- url     : https://prove2.me/submissions/131827af-abe1-4d44-a9ac-63b6ce43b2de

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_75.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDatumInvarianceSupportTransportFrames
import Theorems.hex_ff.hex_08.Thm_P2M_Formalism_L2_Col_ChainCounts_mem_localization_of_smul_mem__f04ca9c88b1f

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.DatTransport
variable {E : Type} [Field E] [NumberField E]

theorem solution {W : Type} [AddCommGroup W] [Module (𝓞 E) W] (q : Ideal (𝓞 E)) [q.IsPrime] (L : Submodule (𝓞 E) W)
    {t : 𝓞 E} (ht : t ∈ q.primeCompl) {v : W} (h : t • v ∈ Formalism.HermitianLatticesTheory.localization₂ q L) : v ∈ Formalism.HermitianLatticesTheory.localization₂ q L := by
  obtain ⟨s, hs, hsv⟩ := h
  exact ⟨s * t, q.primeCompl.mul_mem hs ht, by rwa [mul_smul]⟩
