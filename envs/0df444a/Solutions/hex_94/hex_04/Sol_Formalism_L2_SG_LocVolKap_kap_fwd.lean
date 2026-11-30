-- Prove2me | solution 1 for Formalism.L2.SG.LocVolKap.kap_fwd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:07:59.414034+00:00
-- url     : https://prove2.me/submissions/b22c47a3-890f-458c-9917-3eb44cea60ea

import Mathlib
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_2a.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocVolKap
import Theorems.hex_c1.hex_a7.Thm_Formalism_L2_SG_LocVolKap_smul_eq_sc
import Theorems.hex_6c.hex_67.Thm_Formalism_L2_SG_LocVolKap_rhoV_incl
import Theorems.hex_29.hex_7a.Thm_Formalism_L2_SG_LocVolKap_map_mulVec_rhoV
import Theorems.hex_d4.hex_3d.Thm_Formalism_L2_SG_LocVolKap_incl_mem_Lf
import Theorems.hex_c2.hex_bf.Thm_Formalism_L2_SG_LocVolKap_rhoV_Lf
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocVolKap
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets Formalism.L2.SG.HidaSetting
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable (I : Formalism.MainNotions.S.AutInst) (v : HeightOneSpectrum (𝓞 I.F))
namespace Formalism.L2.SG.LocVolKap
theorem _root_.solution (x : I.Gf) (hx : x ∈ I.Kset) (y : Fin I.n → Fv I.F v ⊗[I.F] I.E)
    (hy : y ∈ latLoc (E := I.E) v (I.L : Set (Fin I.n → I.E))) :
    (I.fmat x).map (rhoE I v) *ᵥ y ∈ latLoc (E := I.E) v (I.L : Set (Fin I.n → I.E)) := by
  have hy' : y ∈ Submodule.span (v.adicCompletionIntegers I.F)
      (ratV (F := I.F) (Fv I.F v) '' (I.L : Set (Fin I.n → I.E))) := hy
  clear hy
  induction hy' using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨l, hl, rfl⟩ := hz
    rw [← rhoV_incl, map_mulVec_rhoV]
    exact rhoV_Lf I v _ ((hx (incl I l)).mp (incl_mem_Lf I l hl))
  | zero =>
    rw [Matrix.mulVec_zero]
    exact zero_mem _
  | add a b _ _ ha hb =>
    rw [Matrix.mulVec_add]
    exact add_mem ha hb
  | smul c a _ ha =>
    rw [smul_eq_sc, Matrix.mulVec_smul, ← smul_eq_sc]
    exact Submodule.smul_mem _ c ha
end Formalism.L2.SG.LocVolKap
