-- Prove2me | solution 1 for P2M_GlobalTheory_Cris_ChernExists_isUnit_of___eb41e8e991fb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:40:28.608599+00:00
-- url     : https://prove2.me/submissions/05df3506-50e6-4eea-817e-2c88ef706342

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_36.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineH2SmallCoverBijectiveStatement
import Definitions.hex_37.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DpExpEqSumRangeOfVanish
import Definitions.hex_e8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltration
import Definitions.hex_22.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsChernExistsUniqueAndIso
import Theorems.hex_08.hex_7b.Thm_GlobalTheory_Cris_ChernExists_exp_add
import Theorems.hex_c2.hex_93.Thm_GlobalTheory_Cris_ChernExists_exp_surj
import Theorems.hex_e6.hex_70.Thm_GlobalTheory_Cris_dpExp_zero
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham
open GlobalTheory GlobalTheory.Cris GlobalTheory.Cris.ChernExists
variable {R : Type} [CommRing R] {I : Ideal R} {γ : DividedPowers I} {X : Scheme.{0}} {s : X ⟶ Sp R}
namespace GlobalTheory.Cris.ChernExists
theorem _root_.solution (T : Thick γ s) {u : T.B} (hu : IsUnit (T.π u)) : IsUnit u := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  obtain ⟨v, rfl⟩ := T.surj v
  obtain ⟨a, ha, e⟩ := exp_surj T (u := u * v) (by rw [map_mul, hv])
  refine IsUnit.of_mul_eq_one (v * dpExp T.δ (-a)) ?_
  rw [← mul_assoc, ← e, ← exp_add T ha (T.J.neg_mem ha), add_neg_cancel, dpExp_zero]
end GlobalTheory.Cris.ChernExists
