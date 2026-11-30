-- Prove2me | solution 1 for GroundTheory.BlockD.SatakeBound.isCosetRep_reps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T15:51:34.036484+00:00
-- url     : https://prove2.me/submissions/d037313d-0c87-4c7b-90a1-8b4bc00563c8

import Mathlib
import Definitions.hex_b0.hex_17.Def_Formalism_UnipotentAdelicQuotients_ThmBInSatake
import Definitions.hex_dc.hex_5b.Def_GroundTheory_IdeleRoots_TorusPowers_SatakeBoundGroup
import Definitions.hex_9f.hex_43.Def_GroundTheory_IdeleRoots_TorusPowers_SatakeBoundReps
import Theorems.hex_2e.hex_07.Thm_GroundTheory_BlockD_SatakeBound_unipC_mem_integralGL
import Theorems.hex_8a.hex_ed.Thm_GroundTheory_BlockD_SatakeBound_exists_torusPow_lamS_eq
import Theorems.hex_4a.hex_d8.Thm_GroundTheory_BlockD_SatakeBound_mk_gMat_eq
import Theorems.hex_02.hex_66.Thm_GroundTheory_BlockD_SatakeBound_mem_reps
import Theorems.hex_22.hex_37.Thm_GroundTheory_Automorphic_Spherical_card_initSeg
import Theorems.hex_5f.hex_24.Thm_GroundTheory_Automorphic_Spherical_exists_gMat
import Theorems.hex_b0.hex_7f.Thm_GroundTheory_Automorphic_Spherical_gMat_injective
import Theorems.hex_99.hex_73.Thm_GroundTheory_Automorphic_Spherical_gMat_mem_minusculeSet
import Theorems.hex_59.hex_99.Thm_GroundTheory_Automorphic_Spherical_mul_mem_minusculeSet


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.BlockD
open GroundTheory.BlockD.SatakeBound
open HeckeCharacterZeroLocus.ThmBIn
open GroundTheory.Automorphic GroundTheory.Automorphic.Spherical GLnLocal Iwasawa Finset Matrix
open scoped ValuativeRel
attribute [local instance] GroundTheory.Automorphic.Spherical.fintypeResidue
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
namespace GroundTheory.BlockD.SatakeBound
theorem _root_.solution {r : ℕ} (hr : r ≤ n) :
    IsCosetRep (integralGL F n : Set (GL (Fin n) F)) (torusPow F n (lamS (initSeg hr))) (reps F n r) := by
  classical
  have hI : (initSeg hr).card = r := card_initSeg hr
  refine ⟨fun γ hγ => ?_, fun x hx => ?_⟩
  · obtain ⟨S, hS, c, rfl⟩ := mem_reps.1 hγ
    obtain ⟨P, hP, hPe⟩ := exists_torusPow_lamS_eq (F := F) (A := S) (B := initSeg hr)
      (by rw [(mem_powersetCard.1 hS).2, hI])
    refine ⟨unipC S c * P⁻¹, (integralGL F n).mul_mem (unipC_mem_integralGL S c)
      ((integralGL F n).inv_mem hP), P, hP, ?_⟩
    rw [gMat, hPe]
    group
  · obtain ⟨a, ha, b, hb, rfl⟩ := hx
    let c₀ : Pairs (initSeg hr) → 𝓀[F] := fun _ => 0
    have hα : torusPow F n (lamS (initSeg hr)) = (unipC (initSeg hr) c₀)⁻¹ * gMat (initSeg hr) c₀ := by
      rw [gMat, inv_mul_cancel_left]
    have hm : a * torusPow F n (lamS (initSeg hr)) * b ∈ minusculeSet F n r := by
      have h := mul_mem_minusculeSet (gMat_mem_minusculeSet _ c₀)
        ((integralGL F n).mul_mem ha ((integralGL F n).inv_mem (unipC_mem_integralGL _ c₀))) hb
      rw [hI] at h
      rw [hα, ← mul_assoc]
      exact h
    obtain ⟨S, hS, c, hc⟩ := exists_gMat hm
    refine ⟨gMat S c, ⟨mem_reps.2 ⟨S, mem_powersetCard.2 ⟨subset_univ _, hS⟩, c, rfl⟩,
      QuotientGroup.eq.1 hc⟩, ?_⟩
    rintro γ ⟨hγ, hγK⟩
    obtain ⟨S', -, c', rfl⟩ := mem_reps.1 hγ
    have h' : (QuotientGroup.mk (gMat S' c') : GL (Fin n) F ⧸ integralGL F n) = QuotientGroup.mk (gMat S c) := by
      rw [hc]
      exact QuotientGroup.eq.2 hγK
    have hSS := mk_gMat_eq h'
    subst hSS
    rw [gMat_injective _ h']
end GroundTheory.BlockD.SatakeBound
