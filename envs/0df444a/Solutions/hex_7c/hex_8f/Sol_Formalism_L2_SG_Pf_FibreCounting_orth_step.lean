-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FibreCounting.orth_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:59:36.902283+00:00
-- url     : https://prove2.me/submissions/dac26864-0a5f-474e-a751-00888dfad986

import Mathlib
import Definitions.hex_3c.hex_eb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_SubMemOfIndQ
import Definitions.hex_bc.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_OrthXflagMaps
import Theorems.hex_73.hex_d2.Thm_Formalism_L2_SG_Pf_FibreCounting_orth_xflag_maps
import Theorems.hex_42.hex_26.Thm_Formalism_L2_SG_Pf_isAutLam_iff
import Theorems.hex_8d.hex_76.Thm_Formalism_L2_SG_Pf_mem_orth_iff_td
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth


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
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FibreCounting
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
  {Λ : Submodule (𝓞 E) S.V} {T : E} {F : LFlag S r T} {n : S.V ≃ₗ[E] S.V}
namespace Formalism.L2.SG.Pf.FibreCounting
theorem _root_.solution (hn : n ∈ NLam Λ F) (j : ℕ) : ∀ x ∈ orth S (Xflag F j), n x - x ∈ orth S (Xflag F (j + 1)) := by
  intro x hx
  have hnx := orth_xflag_maps hn j x hx
  rw [Formalism.L2.SG.Pf.mem_orth_iff_td] at hx hnx ⊢
  intro y hy
  have hiso := ((Formalism.L2.SG.Pf.isAutLam_iff Λ n).1 hn.1).1
  have h1 : n y - y ∈ Xflag F j := hn.2.1 j y hy
  have e : S.hT y (n x - x) = - S.hT (n y - y) (n x) := by
    rw [map_sub, map_sub, LinearMap.sub_apply, ← hiso y x]
    ring
  rw [e, hnx _ h1, neg_zero]
end Formalism.L2.SG.Pf.FibreCounting
