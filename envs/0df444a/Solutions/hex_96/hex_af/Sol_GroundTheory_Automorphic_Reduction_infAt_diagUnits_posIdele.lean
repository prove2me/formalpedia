-- Prove2me | solution 1 for GroundTheory.Automorphic.Reduction.infAt_diagUnits_posIdele
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:45:29.335388+00:00
-- url     : https://prove2.me/submissions/b8531b7c-e166-4a48-aad6-4b43c9b70b3d

import Mathlib
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_25.hex_52.Def_GroundTheory_AutomorphicForms_NormDetDiagUnitsPosRealToUnits
import Theorems.hex_83.hex_96.Thm_GroundTheory_Automorphic_Reduction_infAt_diagUnits
import Theorems.hex_f7.hex_d3.Thm_GroundTheory_Automorphic_Reduction_infiniteProj_posIdele


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set Matrix
open scoped NumberField.AdeleRing RestrictedProduct
open GroundTheory.Global GroundTheory.Global.IdeleGroup
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.Reduction
theorem _root_.solution (w : InfinitePlace K) (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) :
    infAt w (diagUnits n fun i => posIdele (K := K) (r i) (hr i)) =
      diagUnits n (fun i => posRealToUnits w ⟨r i ^ w.mult, pow_pos (hr i) _⟩) := by
  rw [infAt_diagUnits]
  congr 1
  funext i
  exact infiniteProj_posIdele (r i) (hr i) w
end GroundTheory.Automorphic.Reduction
