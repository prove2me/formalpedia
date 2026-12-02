-- Prove2me | solution 1 for Formalism.L2.G.Pend.lenLat_edge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T11:58:16.100165+00:00
-- url     : https://prove2.me/submissions/ffd3cdc4-514c-4c1f-84a8-f0eb13a2363d

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_80.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgePlane
import Definitions.hex_d1.hex_03.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetOfColSpanEq
import Theorems.hex_d3.hex_8d.Thm_Formalism_L2_G_Pend_pQ_ne
import Theorems.hex_c6.hex_60.Thm_Formalism_L2_G_Pend_ordP_mul_zpow
import Theorems.hex_d4.hex_45.Thm_Formalism_L2_G_Pend_lenLat_colSpan
import Theorems.hex_22.hex_8f.Thm_Formalism_L2_G_Pend_det_dD
import Theorems.hex_17.hex_f7.Thm_Formalism_L2_G_Pend_edge_le
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f5.hex_0c.Thm_Formalism_MainNotions_G_LatticeSystems_lc_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem
variable (W : Type) {Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq]
variable {W}
namespace Formalism.L2.G.Pend
theorem _root_.solution [IsDomain W] [IsDiscreteValuationRing W] [IsFractionRing W Qq] {p n' r k : ℕ}
    (hp : Irreducible (p : W)) (hcard : Nat.card (W ⧸ Ideal.span {(p : W)}) = p ^ n') (hp2 : 2 ≤ p) (hn : 0 < n')
    (e : Edge W Qq k) (he : IsEdge p n' r e) : lenLat W p e.src = lenLat W p e.tgt - r := by
  obtain ⟨g, hg, hs, ht⟩ := Formalism.MainNotions.G.LatticeSystems.lc_main p n' r k hp hcard hp2 hn e he
  have hrk := edge_le hp hcard hp2 hn e he
  have hpq := pQ_ne (W := W) (Qq := Qq) hp
  have hdD : (Matrix.diagonal fun c : Fin k => if c.val < r then ((p : Qq))⁻¹ else 1).det = (p : Qq) ^ (-(r : ℤ)) :=
    det_dD p r k hrk
  have hgd : IsUnit (g * Matrix.diagonal fun c : Fin k => if c.val < r then ((p : Qq))⁻¹ else 1).det := by
    rw [Matrix.det_mul, hdD]
    exact hg.mul (isUnit_iff_ne_zero.mpr (zpow_ne_zero _ hpq))
  rw [hs, ht, lenLat_colSpan hp g hg, lenLat_colSpan hp _ hgd, Matrix.det_mul, hdD, ordP_mul_zpow hp hg.ne_zero]
  ring
end Formalism.L2.G.Pend
