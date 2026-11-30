-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.GL.cls_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:23:03.869347+00:00
-- url     : https://prove2.me/submissions/32514813-ade7-4e95-8eb8-0b8a4db3f6b0

import Definitions.hex_1b.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_NormOneIsCoboundaryUnramifiedQuadratic
import Definitions.hex_21.hex_29.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LatticeProperties_LeftMulMatrixEmbeddingDetEqNorm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open QuadraticAlgebra UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc Matrix
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.GL
variable {O : Type} [CommRing O] {K : Type} [Field K] [Algebra O K] {τ : K}
namespace UpperTheory.V.Z.Sym.Loc.GL
theorem _root_.solution (t : Etau K τ) (S : Set (Etau K τ)) :
    cls τ ((t * ·) '' S) = (fun S => (t * ·) '' S) '' cls τ S := by
  ext T
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨_, ⟨r, rfl⟩, by simp [← Set.image_comp, Function.comp_def]⟩
  · rintro ⟨_, ⟨r, rfl⟩, rfl⟩
    exact ⟨r, by simp [← Set.image_comp, Function.comp_def]⟩
end UpperTheory.V.Z.Sym.Loc.GL
