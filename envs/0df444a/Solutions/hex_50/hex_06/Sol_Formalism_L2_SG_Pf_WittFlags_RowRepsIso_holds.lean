-- Prove2me | solution 1 for Formalism.L2.SG.Pf.WittFlags.RowRepsIso_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:41:31.508895+00:00
-- url     : https://prove2.me/submissions/4f647340-09d0-41f9-ab8e-b57699371d14

import Mathlib
import Definitions.hex_ab.hex_ca.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WittFlags
import Definitions.hex_85.hex_16.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_MemPerpMapFlag
import Theorems.hex_68.hex_9b.Thm_Formalism_L2_SG_Pf_WittFlags_LatIso_holds
import Theorems.hex_3a.hex_0f.Thm_Formalism_L2_SG_Pf_WittFlags_gmap_gmap_inv
import Theorems.hex_bd.hex_85.Thm_Formalism_L2_SG_Pf_WittFlags_gmap_inv_gmap
import Theorems.hex_7e.hex_0d.Thm_Formalism_L2_SG_Pf_WittFlags_gmap_mul
import Theorems.hex_d0.hex_13.Thm_Formalism_L2_SG_Pf_gmap_inv_gmap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PackageTie2
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.WittFlags
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf.WittFlags
theorem _root_.solution (D : D7) : Formalism.L2.SG.TermTieOf.RowRepsIso D := by
  have hL := LatIso_holds D
  intro β hβ T F0 what₂ hR
  obtain ⟨hrow, huniq⟩ := hR
  refine ⟨?_, ?_⟩
  · intro Λ hΛ
    obtain ⟨Λ0, h0, rfl⟩ := Finset.mem_image.1 hΛ
    exact Formalism.L2.SG.TermTieOf.rowLat_map hL β hβ F0 Λ0 (hrow Λ0 h0)
  · intro Λ hΛ
    have h0 : IsRowLat D F0 (Formalism.HermitianLatticesTheory.gmap β⁻¹ Λ) := by
      have h := Formalism.L2.SG.TermTieOf.rowLat_map hL β⁻¹ (inv_mem hβ) (Formalism.L2.SG.Saturated.mapFlag β hβ F0) Λ hΛ
      rw [mapFlag_inv] at h
      exact h
    obtain ⟨M, ⟨hM, γ, hγ, hγM⟩, hU⟩ := huniq _ h0
    refine ⟨Formalism.HermitianLatticesTheory.gmap β M, ⟨Finset.mem_image_of_mem _ hM, β * γ * β⁻¹, stabF_conj β hβ F0 hγ, ?_⟩, ?_⟩
    · rw [gmap_mul, gmap_mul, gmap_inv_gmap, hγM, gmap_gmap_inv]
    · rintro N ⟨hN, γ', hγ', hγN⟩
      obtain ⟨M', hM', rfl⟩ := Finset.mem_image.1 hN
      have hM'M : M' = M := by
        refine hU M' ⟨hM', β⁻¹ * γ' * β, stabF_conj_inv β hβ F0 hγ', ?_⟩
        rw [gmap_mul, gmap_mul, hγN]
      rw [hM'M]
end Formalism.L2.SG.Pf.WittFlags
