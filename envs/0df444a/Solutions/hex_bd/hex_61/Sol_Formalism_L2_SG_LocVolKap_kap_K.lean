-- Prove2me | solution 1 for Formalism.L2.SG.LocVolKap.kap_K
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:19:38.25672+00:00
-- url     : https://prove2.me/submissions/70e57cd3-640c-4083-a1dd-a4c0ae000cbe

import Mathlib
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_2a.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocVolKap
import Theorems.hex_bd.hex_8a.Thm_Formalism_L2_SG_LocVolKap_fmat_inv_mul
import Theorems.hex_b7.hex_d4.Thm_Formalism_L2_SG_LocVolKap_kset_inv
import Theorems.hex_94.hex_04.Thm_Formalism_L2_SG_LocVolKap_kap_fwd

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
theorem _root_.solution (x : I.Gf) (hx : x ∈ I.Kset) :
    kap I v x ∈ Kv I.cm.sig I.J (I.L : Set (Fin I.n → I.E)) v := by
  show ∀ y, y ∈ latLoc (E := I.E) v (I.L : Set (Fin I.n → I.E)) ↔
    (I.fmat x).map (rhoE I v) *ᵥ y ∈ latLoc (E := I.E) v (I.L : Set (Fin I.n → I.E))
  intro y
  refine ⟨kap_fwd I v x hx y, fun h => ?_⟩
  have h2 := kap_fwd I v x⁻¹ (kset_inv I x hx) _ h
  rwa [Matrix.mulVec_mulVec, ← Matrix.map_mul, fmat_inv_mul,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec] at h2
end Formalism.L2.SG.LocVolKap
