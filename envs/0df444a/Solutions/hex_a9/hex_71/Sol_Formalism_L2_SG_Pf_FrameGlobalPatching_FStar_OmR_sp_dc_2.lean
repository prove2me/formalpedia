-- Prove2me | solution 2 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.OmR.sp_dc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:34:17.518283+00:00
-- url     : https://prove2.me/submissions/f813801b-677d-4078-8be4-e4b517a69502

import Mathlib
import Definitions.hex_a8.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarOmPart
import Definitions.hex_8a.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarNMove
import Definitions.hex_e6.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarOmRepPf
import Theorems.hex_24.hex_c0.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_OmR_sp_map_eq
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span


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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
open OmP
open Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.OmR
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {Λ : Submodule (𝓞 E) S.V} {T T' : E} (F : LFlag S r T)
variable {F}
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.OmR
theorem _root_.solution {F₁ F₂ : LFlag S r T'} {n m : S.V ≃ₗ[E] S.V} (hm : m ∈ NLam Λ F₁)
    (h : ∀ a, frame F₂ a = n (m (frame F₁ a))) :
    Submodule.span E (Set.range F₂.fl.fvec) = (Submodule.span E (Set.range F₁.fl.fvec)).map (n : S.V →ₗ[E] S.V) := by
  have e : F₂.fl.fvec = ((n : S.V →ₗ[E] S.V) ∘ₗ (m : S.V →ₗ[E] S.V)) ∘ F₁.fl.fvec := funext h
  rw [e, Set.range_comp, ← Submodule.map_span, Submodule.map_comp, sp_map_eq hm]
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.OmR
