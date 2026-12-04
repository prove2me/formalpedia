-- Prove2me | solution 1 for GlobalTheory.Vanishing.tw_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:06:44.189211+00:00
-- url     : https://prove2.me/submissions/ecc28dd9-9e3a-4e0a-abee-7370f529a524

import Mathlib
import Definitions.hex_ce.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsQuasiRegularSeqOfIsFreeGen
import Definitions.hex_ab.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiRegularAlongOfEtale
import Theorems.hex_fb.hex_db.Thm_GlobalTheory_Adelic_ideal_cutIdeal
import Theorems.hex_82.hex_94.Thm_GlobalTheory_Adelic_mem_support_cutIdeal
import Theorems.hex_6e.hex_06.Thm_GlobalTheory_Cartier_ext_germ
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_f5.hex_4a.Thm_ReciprocityTheory_AnForm_R_ds_stalkId_eq_map
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_a8.hex_4d.Thm_ReciprocityTheory_AnForm_R_mem_support_iff_stalkId
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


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
open GlobalTheory GlobalTheory.Vanishing
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open ReciprocityTheory.AnForm.R (ds_stalkId_eq_map mem_support_iff_stalkId)
open ReciprocityTheory.AnForm.R.FinalTheorems (stalkId)
open GlobalTheory.LB GlobalTheory.CechPic GlobalTheory.TangentOrigin
open GlobalTheory.TopForm (le_preimage_inf)
open GlobalTheory.Adelic (cutIdeal ideal_cutIdeal mem_support_cutIdeal)
open H0
variable {k : Type} [CommRing k] {Y T : Scheme.{0}}
variable {p : Y ⟶ Sp k} {L M : LB Y} (hM : M.IsLB) (hL : L.IsLB) {O : Y.Opens}
  {I : Y.IdealSheafData} {n l : ℤ} {a b : ℕ} {ι : Type}
namespace GlobalTheory.Vanishing
theorem _root_.solution (hM : M.IsLB) (hL : L.IsLB) {f g : H0 p (tw M L n) O}
    (h : ∀ i j y hy (hi : y ∈ M.U i) (hj : y ∈ L.U j),
      germ (twIdx n i j) y hy (mem_tw_U.2 ⟨hi, hj⟩) f =
        germ (twIdx n i j) y hy (mem_tw_U.2 ⟨hi, hj⟩) g) : f = g :=
  ext_germ fun y hy => let ⟨i, hi⟩ := exists_chart hM y; let ⟨j, hj⟩ := exists_chart hL y
    ⟨_, _, h i j y hy hi hj⟩
end GlobalTheory.Vanishing
