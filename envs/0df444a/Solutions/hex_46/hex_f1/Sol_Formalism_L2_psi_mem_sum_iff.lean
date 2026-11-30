-- Prove2me | solution 1 for Formalism.L2.psi_mem_sum_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:48:00.233646+00:00
-- url     : https://prove2.me/submissions/6651c078-fbc4-4386-9ec3-6f84d27f04bc

import Definitions.hex_36.hex_6c.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverThm
import Definitions.hex_f4.hex_0d.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverLen
import Definitions.hex_20.hex_b1.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverEta
import Theorems.hex_5d.hex_57.Thm_Formalism_L2_NCov_E_le_part
import Theorems.hex_f8.hex_07.Thm_Formalism_L2_psi_mem_E_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Module Module.End
open Formalism Formalism.L2
variable {D : D7} {M : MtFam D}
namespace Formalism.L2
theorem _root_.solution (T : NormalizedLocalCompatibility D M) (hact : PsiAct T) {j : ℕ} {w : D.what₂.places.Pl} {i : D.nd.Loc}
    (h : i ∈ D.nd.locs j w) (Y : Set (D.nd.X i))
    (y : TensorProduct (D.nd.O i) (FractionRing (D.nd.O i)) (D.nd.Mt i)) :
    y ∈ D.nd.eigSum i Y ↔
      T.Psi j w i h y ∈ ⨆ x ∈ Y, NCov.E (heckeAlg T.B j w) (T.ptX j w i h x).1 := by
  haveI : RingHomSurjective (T.phK j w i h).toRingHom := ⟨(T.phK j w i h).surjective⟩
  have hx : ∀ x, (heckeEig (D.nd.T i) (D.nd.act i) x).map (T.Psi j w i h) =
      NCov.E (heckeAlg T.B j w) (T.ptX j w i h x).1 := by
    intro x
    ext z
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (psi_mem_E_iff T hact h x y).1 hy
    · intro hz
      have hz' : z ∈ NCov.part (heckeAlg T.B j w) (T.mx j w i) := by
        have := NCov.E_le_part (heckeAlg T.B j w) (T.ptX j w i h x).1 hz
        rwa [(T.ptX j w i h x).2.1] at this
      obtain ⟨y, rfl⟩ := (T.Psi_range j w i h z).1 hz'
      exact ⟨y, (psi_mem_E_iff T hact h x y).2 hz, rfl⟩
  have hmap : (D.nd.eigSum i Y).map (T.Psi j w i h) =
      ⨆ x ∈ Y, NCov.E (heckeAlg T.B j w) (T.ptX j w i h x).1 := by
    unfold NData.eigSum
    rw [Submodule.map_iSup]
    refine iSup_congr fun x => ?_
    rw [Submodule.map_iSup]
    exact iSup_congr fun _ => hx x
  rw [← hmap]
  constructor
  · intro hy; exact Submodule.mem_map_of_mem hy
  · rintro ⟨y', hy', e⟩
    rwa [← T.Psi_inj j w i h e]
end Formalism.L2
