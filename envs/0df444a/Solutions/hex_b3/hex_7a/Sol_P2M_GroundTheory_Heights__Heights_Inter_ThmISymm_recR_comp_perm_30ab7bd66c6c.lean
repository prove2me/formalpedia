-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_ThmISymm_recR_comp_perm_30ab7bd66c6c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T15:46:56.607945+00:00
-- url     : https://prove2.me/submissions/6ab14c5c-7a4c-4d67-9437-2a0c7efa5250

import Mathlib
import Definitions.hex_f4.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsArith
import Definitions.hex_3d.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsWellDefined
import Definitions.hex_ac.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ThmIExistsFamily
import Definitions.hex_80.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PChoice
import Definitions.hex_ea.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_NotLtLtOfMemMinimalPrimes
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_6a.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PThmISymm
import Theorems.hex_ee.hex_33.Thm_P2M_GroundTheory_Heights__Heights_Inter_ThmISymm_geoNum_comp_perm_a68f58b0bb57
import Theorems.hex_c6.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_Inter_ptsIntegral_comp_perm_91c7c4e989fe
import Theorems.hex_55.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_divSuppArith


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2
noncomputable section
open GroundTheory.Heights₂.Heights.Inter.ThmISymm
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.Inter.ThmISymm
theorem _root_.solution
    (hEU : ∀ (p : ℕ) [Fact p.Prime], ReciprocityTheory.ChartRestriction.G.AI.I1.ExistsUniqueStatement (ZMod p) ι)
    (hSy : ∀ (p : ℕ) [Fact p.Prime], ReciprocityTheory.ChartRestriction.G.AI.I1.SymmStatement (ZMod p) ι)
    (hGN : ReciprocityTheory.ChartRestriction.G.AI.I1.GeoNumStatement ι) (hFC : FibreCompStatement)
    (I : Ideal (MRing ι) → (n : ℕ) → (Fin n → HermLine ι) → ℝ) {P : Ideal (MRing ι)} {n : ℕ}
    (hP : IsArithVar P (n + 1)) (L : Fin n → HermLine ι) (B : HermLine ι) {s : MRing ι}
    (hs : IsSectionOn P B s) (τ : Equiv.Perm (Fin n))
    (hI : ∀ W, IsArithVar W n → I W n (L ∘ τ) = I W n L) :
    recR I P (L ∘ τ) B s = recR I P L B s := by
  unfold recR
  congr 1
  · refine finsum_mem_congr rfl fun W hW => ?_
    congr 1
    split_ifs with hh
    · exact hI W ((divSuppArith K ι P n B s W hP hs hW).1 hh)
    · have h := geoNum_comp_perm hEU hSy hGN hFC hP hs hW hh (fun j => (L j).a) τ
      have h' : geoNum n W (fun j => ((L ∘ τ) j).a) = geoNum n W (fun j => (L j).a) := h
      rw [h']
  · exact ptsIntegral_comp_perm P (fun j z => Real.log ((L j).h z)) τ _
end GroundTheory.Heights₂.Heights.Inter.ThmISymm
