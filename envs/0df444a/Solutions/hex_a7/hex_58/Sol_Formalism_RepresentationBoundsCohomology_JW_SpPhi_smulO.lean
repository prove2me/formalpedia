-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JW.SpPhi.smulO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:17:47.847295+00:00
-- url     : https://prove2.me/submissions/5c57e36a-68a9-465c-be21-2f069fba8406

import Definitions.hex_51.hex_7d.Def_Formalism_WachLatticeTwists_DenseTopActions_DenseTopActionProofs_OneAddPowSubOne
import Definitions.hex_f7.hex_f6.Def_Formalism_WachLatticeTwists_DenseTopActions_DenseTopActionProofs_QPowInj
import Theorems.hex_4b.hex_d0.Thm_Formalism_RepresentationBoundsCohomology_JW_Phi_smul
import Theorems.hex_fe.hex_3c.Thm_Formalism_RepresentationBoundsCohomology_JW_SpPhi_sum
import Theorems.hex_7e.hex_c3.Thm_Formalism_RepresentationBoundsCohomology_JW_SpPhi_smulAs
import Theorems.hex_2c.hex_f8.Thm_Formalism_RepresentationBoundsCohomology_JW_SpPhi_ofN
import Theorems.hex_4f.hex_e2.Thm_Formalism_RepresentationBoundsCohomology_JW_inN_smul
import Theorems.hex_ee.hex_28.Thm_Formalism_RepresentationBoundsCohomology_JW_lc_smul_family


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JW
open Matrix Formalism.RepresentationBoundsCohomology.N1 Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
variable {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {S : HidaSetting O A} {ι : Type}
  {pr : Equiv.Perm ι} {D : Type} [AddCommGroup D] [Module A D] [Module O D] [IsScalarTower O A D]
  {W : NData S ι pr D} {As : Type} [CommRing As] {jS : As →+* (ι → A)} {r : ℕ}
namespace Formalism.RepresentationBoundsCohomology.JW
namespace SpPhi
theorem _root_.solution (φs : As →+* As) (hφs : ∀ a i, jS (φs a) i = S.φ (jS a (pr i)))
    {b : Fin r → ι → D} (hb : BasisN W jS b) {z : ι → D} (o : O) (h : SpPhi W jS b z) :
    SpPhi W jS b ((fun _ => algebraMap O A o : ι → A) • z) := by
  obtain ⟨c, rfl⟩ := h
  rw [← lc_smul_family]
  refine SpPhi.sum _ _ fun k _ => SpPhi.smulAs _ ?_
  have : (fun _ => algebraMap O A o : ι → A) • Phi W (b k)
      = Phi W ((fun _ => algebraMap O A o : ι → A) • b k) := by
    rw [Phi_smul]
    congr 1
    funext i
    simp
  show SpPhi W jS b ((fun _ => algebraMap O A o : ι → A) • Phi W (b k))
  rw [this]
  exact SpPhi.ofN φs hφs hb (inN_smul _ (hb.mem k))
end SpPhi
end Formalism.RepresentationBoundsCohomology.JW
