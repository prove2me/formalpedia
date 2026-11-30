-- Prove2me | solution 1 for Formalism.IrreducibleCountingLemmas.GaloisIrreducibility.gelfand_graev_multiplicity_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T01:27:10.035182+00:00
-- url     : https://prove2.me/submissions/85dd568b-7752-40a0-9134-f2ca4e606a98

import Definitions.hex_e8.hex_f4.Def_Formalism_PadicSubsetSums_StableGradedCounts_LocalEstimateIVOfTypeSetWeight
import Definitions.hex_97.hex_27.Def_Lemmata_TwistedIdempotents_TwistedIdem
import Definitions.hex_ec.hex_24.Def_Formalism_PadicSubsetSums_StableGradedCounts_MemBesselSetZeroIffUpperTriangular
import Theorems.hex_f3.hex_87.Thm_Formalism_IrreducibleCountingLemmas_GaloisIrreducibility_hecke_comm
import Theorems.hex_ab.hex_73.Thm_Formalism_IrreducibleCountingLemmas_GaloisIrreducibility_gelfand_trick
import Theorems.hex_6b.hex_2e.Thm_Formalism_IrreducibleCountingLemmas_GaloisIrreducibility_besselSpace_zero_eq_equivariant
import Theorems.hex_c6.hex_32.Thm_Formalism_IrreducibleCountingLemmas_GaloisIrreducibility_bruhat_exists
import Theorems.hex_32.hex_38.Thm_Formalism_IrreducibleCountingLemmas_GaloisIrreducibility_GTAlt_transfer
import Theorems.hex_f2.hex_d2.Thm_Formalism_IrreducibleCountingLemmas_GaloisIrreducibility_flipG_mul
import Theorems.hex_f8.hex_97.Thm_Formalism_IrreducibleCountingLemmas_GaloisIrreducibility_flipG_flipG
import Theorems.hex_c8.hex_83.Thm_Formalism_IrreducibleCountingLemmas_GaloisIrreducibility_flip_char
import Theorems.hex_ba.hex_8b.Thm_Formalism_IrreducibleCountingLemmas_GaloisIrreducibility_flip_mono
import Theorems.hex_c1.hex_52.Thm_Formalism_IrreducibleCountingLemmas_GaloisIrreducibility_mono_not_adm
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8



set_option autoImplicit false
open Finset Matrix
open Formalism Formalism.IrreducibleCountingLemmas Formalism.IrreducibleCountingLemmas.GaloisIrreducibility
namespace Formalism.IrreducibleCountingLemmas.GaloisIrreducibility
theorem _root_.solution : GelfandGraevMultOne := by
  intro K V _ _ _ _ _ N ψ₀ ρ hψ hirr
  classical
  have : Fintype (GL (Fin N) K) := Fintype.ofFinite _
  rw [besselSpace_zero_eq_equivariant]
  refine gelfand_trick ρ (uniSub K N) (uniChar ψ₀ N) ?_ hirr
  refine hecke_comm flipG flipG_mul flipG_flipG (uniSub K N) (uniChar ψ₀ N) (flip_char ψ₀) ?_
  intro g
  obtain ⟨u, u', hu, hu', π, t, ht, hn⟩ := bruhat_exists g
  refine GTAlt.transfer flipG flipG_mul (uniSub K N) (uniChar ψ₀ N) (flip_char ψ₀) ⟨u, hu⟩ ⟨u', hu'⟩
    g ?_
  by_cases hadm : MonoAdm π t
  · left
    refine ⟨1, 1, ?_, by simp⟩
    rw [flip_mono _ π t hn hadm]
    simp
  · right
    exact mono_not_adm ψ₀ hψ _ π t ht hn hadm
end Formalism.IrreducibleCountingLemmas.GaloisIrreducibility
