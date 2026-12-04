-- Prove2me | solution 1 for Formalism.IndefR.CxPass.PassRep.range_cv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:39:23.974079+00:00
-- url     : https://prove2.me/submissions/da068926-d4df-4b25-9f71-1d8a094d495e

import Mathlib
import Definitions.hex_15.hex_fc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSk
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_6c.hex_72.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassRep
import Theorems.hex_df.hex_d7.Thm_Formalism_L2_DIV_subspace_image_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.L2.GlobalTheoryTheory.DivPassage
open Formalism.IndefR.CxPass.PassRep
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  (B : BlockDat K G Pl0)
namespace Formalism.IndefR.CxPass.PassRep
theorem _root_.solution (ℓ : Lvl K G) (Z : Submodule K B.S.Forms) (w : Fin B.S.dim → K) :
    (∃ y, cv B ℓ Z y = w) ↔ w ∈ B.coord Z ∧ w ∈ LinearMap.range (B.vE ℓ).mulVecLin := by
  have hs := (subspace_image_spec K _ (B.Z0 ℓ Z)).2
  constructor
  · rintro ⟨y, rfl⟩
    have hy : (B.zE ℓ Z).mulVec y ∈ B.Z0 ℓ Z := by
      rw [← hs]
      exact ⟨y, rfl⟩
    exact ⟨hy, ⟨_, rfl⟩⟩
  · rintro ⟨hZ, u, rfl⟩
    have hu : u ∈ B.Z0 ℓ Z := hZ
    rw [← hs] at hu
    obtain ⟨y, rfl⟩ := hu
    exact ⟨y, rfl⟩
end Formalism.IndefR.CxPass.PassRep
