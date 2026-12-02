-- Prove2me | solution 1 for GroundTheory.ProfCoh.LeibnizPairing.piHomologyIso_hom_pi_homology
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T09:40:54.629159+00:00
-- url     : https://prove2.me/submissions/67be3e23-bef7-4dc0-a7eb-ce82e497487c

import Mathlib
import Definitions.hex_c5.hex_7a.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_Pairing
import Definitions.hex_04.hex_1f.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_HomologyMapPiLiftPiHomologyIsoHom
import Definitions.hex_28.hex_70.Def_GroundTheory_ProfiniteCohomology_CupProducts_Pairing
import Definitions.hex_de.hex_e1.Def_GroundTheory_ProfiniteCohomology_CupProducts_Functoriality
import Definitions.hex_4b.hex_fd.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_CupLeibniz
import Theorems.hex_89.hex_64.Thm_GroundTheory_ProfCoh_piHomologyIso_hom_apply
import Theorems.hex_47.hex_85.Thm_P2M_GroundTheory_ProfCoh_LeibnizPairing_homology_homology__dae187d8c8b7
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_ProfCoh_LeibnizPairing_homology_homology__dae187d8c8b7



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits MonoidalCategory groupCohomology GroundTheory.GroupCoh
universe u
open GroundTheory.ProfCoh.LeibnizPairing
variable {k : Type u} [CommRing k] {ι : Type u} {K N P : ι → CochainComplex (ModuleCat.{u} k) ℕ}
  (μs : ∀ v, LeibnizPairing (K v) (N v) (P v))
namespace GroundTheory.ProfCoh.LeibnizPairing
theorem _root_.solution {r s n : ℕ} (h : r + s = n)
    (x : (piComplex K).homology r) (y : (piComplex N).homology s) (v : ι) :
    (piHomologyIso P n).hom.hom ((pi μs).homology h x y) v =
      (μs v).homology h ((piHomologyIso K r).hom.hom x v) ((piHomologyIso N s).hom.hom y v) := by
  obtain ⟨x, rfl⟩ := homologyπ_hom_surjective _ r x
  obtain ⟨y, rfl⟩ := homologyπ_hom_surjective _ s y
  rw [piHomologyIso_hom_apply, piHomologyIso_hom_apply, piHomologyIso_hom_apply,
    homology_homologyπ, homologyMap_homologyπ_apply, homologyMap_homologyπ_apply,
    homologyMap_homologyπ_apply, homology_homologyπ]
  congr 1
  apply iCycles_hom_injective
  rw [iCycles_cyclesMap_apply, iCycles_cycles, iCycles_cycles, iCycles_cyclesMap_apply,
    iCycles_cyclesMap_apply]
  rfl
end GroundTheory.ProfCoh.LeibnizPairing
