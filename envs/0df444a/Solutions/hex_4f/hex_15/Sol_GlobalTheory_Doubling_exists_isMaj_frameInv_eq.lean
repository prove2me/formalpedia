-- Prove2me | solution 1 for GlobalTheory.Doubling.exists_isMaj_frameInv_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:28:11.753655+00:00
-- url     : https://prove2.me/submissions/a6f678bb-6b0b-44c0-8205-09d3542f00c8

import Mathlib
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_49.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsArchEquivEq
import Definitions.hex_1f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisAdaptedToCartanInvolution
import Definitions.hex_d8.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StabiliserEqCentraliserCartan
import Theorems.hex_99.hex_ae.Thm_GlobalTheory_Doubling_exists_frame_of_isCartanInv
import Theorems.hex_81.hex_93.Thm_GlobalTheory_Doubling_compAt_eq_map
import Theorems.hex_79.hex_2e.Thm_GlobalTheory_Doubling_isMaj_iff
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_14.hex_54.Thm_GlobalTheory_AdelicU_Frames_exists_isLatticeFrame_of_arch
import Theorems.hex_5d.hex_55.Thm_GlobalTheory_AdelicU_isCMExt_host
import Theorems.hex_c5.hex_7b.Thm_GlobalTheory_AdelicU_placeOf_bijective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Doubling
open scoped TensorProduct Matrix ComplexOrder
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open Formalism.IndefR.Datum (IsCartanInv InfFam compAt)
open Formalism.MainNotions.StandardLattice (infMat)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {θ : InfFam D}
variable {V : HSp D} {a : GL (Fin V.rank) (AE D)}
namespace GlobalTheory.Doubling
theorem _root_.solution (hθ : IsInfFam θ) {s : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ}
    (hs : ∀ τ, IsCartanInv (gramAt D V τ) (s τ)) :
    ∃ a, IsMaj V a ∧ IsLatticeFrame (frameLat V) a ∧ ∀ τ, frameInv θ V a τ = s τ := by
  choose b ε h1 h2 using fun τ => exists_frame_of_isCartanInv (hs τ)
  let e := fun τ => RingEquiv.ofBijective _ (infEmb_bijective (isCMExt_host D) (embOverOf D τ))
  let p := Equiv.ofBijective _ (placeOf_bijective D)
  let P := fun w : InfinitePlace D.host.F => GL (Fin V.rank) (w.Completion ⊗[D.host.F] D.host.E)
  let c : ∀ τ, P (p τ) := fun τ => bc (e τ).symm.toRingHom (b τ)
  obtain ⟨a, ha, hw⟩ := Frames.exists_isLatticeFrame_of_arch (frameLat V) (Equiv.piCongrLeft P p c)
  have hb : ∀ τ, compAt θ τ a.1 = (b τ).1 := fun τ => by
    have := hw (p τ)
    rw [Equiv.piCongrLeft_apply_apply] at this
    rw [compAt_eq_map hθ]
    refine (congrArg (fun x : P (p τ) => x.1.map (infEmb (embOverOf D τ))) this).trans ?_
    exact Matrix.ext fun i j => (e τ).apply_symm_apply _
  refine ⟨a, (isMaj_iff hθ).2 fun τ => ⟨ε τ, ?_⟩, ha, fun τ => ?_⟩
  · rw [hb, h1]
  · rw [frameInv, hb, h2]
end GlobalTheory.Doubling
