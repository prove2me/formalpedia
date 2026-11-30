-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LieModel.mem_lat_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:49:00.27008+00:00
-- url     : https://prove2.me/submissions/78a96dfc-99e6-41b7-918c-d0d2c00950f7

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_9c.hex_4b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_InjectiveOfIsCptGen
import Definitions.hex_0a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StdSmoothMvPolynomial
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Theorems.hex_e7.hex_b0.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_extends_zero
import Theorems.hex_4e.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_add
import Theorems.hex_92.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open LieTangent
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
variable {G : Over X} [GrpObj G] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {E : Type} [AddCommGroup E] [Module Ω E]
open GlobalTheory.CompanionTheory.Ar.LieModel
variable (M : LieModel G ξ E)
variable {M}
namespace GlobalTheory.CompanionTheory.Ar.LieModel
theorem _root_.solution (M : LieModel G ξ E) (p : Cpt ξ) (e : E) : e ∈ M.lat p ↔ ∃ v, M.Extends p e v := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span h⟩
  induction h using Submodule.span_induction with
  | mem e he => exact he
  | zero => exact ⟨_, M.extends_zero p⟩
  | add a b _ _ ha hb => exact ⟨_, ha.choose_spec.add hb.choose_spec⟩
  | smul c a _ ha =>
    obtain ⟨_, s, rfl⟩ := c
    exact ⟨_, ha.choose_spec.smul s⟩
end GlobalTheory.CompanionTheory.Ar.LieModel
