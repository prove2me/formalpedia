-- Prove2me | solution 1 for Formalism.L2.DIV.du_Lprime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:22:56.956323+00:00
-- url     : https://prove2.me/submissions/519d5a23-c3a5-4ed1-b145-e6e22082db09

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Theorems.hex_92.hex_0b.Thm_Formalism_L2_DIV_du_mem_dualFr_tl
import Theorems.hex_f5.hex_e4.Thm_Formalism_L2_DIV_du_mem_gLat
import Theorems.hex_af.hex_4b.Thm_Formalism_L2_DIV_du_hform
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable {E F K : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Field K] [NumberField K] {n : ℕ}
namespace Formalism.L2.DIV
theorem _root_.solution (cE : E →+* E) (Jg : GL (Fin n) E) (L L' : Submodule (𝓞 E) (Fin n → E))
    (hL' : ∀ y, y ∈ L' ↔ ∀ x ∈ L, Formalism.UG.hform cE (Jg : Matrix (Fin n) (Fin n) E) x y ∈ (algebraMap (𝓞 E) E).range) :
    L' = gLat Jg⁻¹ (dualFr (du_tl cE L)) := by
  ext y
  rw [hL', du_mem_gLat, inv_inv, du_mem_dualFr_tl]
  refine forall₂_congr fun x _ => ?_
  rw [du_hform, Submodule.mem_one, RingHom.mem_range]
end Formalism.L2.DIV
