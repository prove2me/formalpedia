-- Prove2me | solution 1 for GlobalTheory.Published.ArithHilbertSamuel.volNef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:04:42.011747+00:00
-- url     : https://prove2.me/submissions/7e24c6da-5988-4967-86bc-3aacbf263f37

import Mathlib
import Definitions.hex_55.hex_06.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__VolHomog_f929d41cd7910941
import Definitions.hex_10.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SmallSecTensTriv_0eb743cfefdcebfb
import Theorems.hex_e6.hex_56.Thm_GlobalTheory_Published_ArithHilbertSamuel_of_triv
import Theorems.hex_eb.hex_30.Thm_GlobalTheory_Published_ArithHilbertSamuel_tendsto_of_triv
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_ce.hex_e0.Thm_GlobalTheory_HermLB_zero_mem_smallSec
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology Asymptotics
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ArInt GlobalTheory.CxPts GlobalTheory.CechPic
open GlobalTheory GlobalTheory.Published
open GlobalTheory.Published.ArithHilbertSamuel
variable {k : Type} [CommRing k] {X : Scheme.{0}} {p : X ⟶ Sp k} {D : ℕ}
variable [IsIntegral X] {L : HermLB p} {a : ℝ}
namespace GlobalTheory.Published.ArithHilbertSamuel
theorem _root_.solution (h : ArithHilbertSamuel) : VolNef := fun k _ X _ p D hX L a hL ha => by
  refine Tendsto.limsup_eq (((continuous_coe_real_ereal.tendsto a).comp
    (h.tendsto_of_triv hX hL ha)).congr' ?_)
  filter_upwards [(h.of_triv hX hL ha).1] with m hm
  have h0 : 0 < (L.pow m).smallSec.ncard := (Set.ncard_pos hm).2 ⟨_, (L.pow m).zero_mem_smallSec⟩
  rw [← hm.cast_ncard_eq, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast,
    ENNReal.log_ofReal_of_pos (by exact_mod_cast h0), ← EReal.coe_mul]
  rfl
end GlobalTheory.Published.ArithHilbertSamuel
