-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenHeightsNonneg_proof_b39544790e18
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T16:59:52.786983+00:00
-- url     : https://prove2.me/submissions/1e50376e-5ef5-47c6-8383-00054bd7cd84

import Mathlib
import Definitions.hex_76.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StSmallGenHeightsNonneg
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_a6.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PSmallGenHeightsNonneg
import Theorems.hex_db.hex_96.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenHeightsNonneg_not_isHorizontal_of_mem_divSupp_83ed98e8440c
import Theorems.hex_36.hex_65.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenHeightsNonneg_arInt_nonpos_d0b1297cca81

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory
noncomputable section
open SmallGenHeightsNonneg
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace SmallGenHeightsNonneg
theorem _root_.solution : SmallGenHeightsNonneg.Statement := by
  intro K _ ι _ P A II q w hII hA hAnn hw hgen hsmall W hW hPW
  obtain ⟨j, hj⟩ := hgen W hW.2.1 hPW
  set a : K → ℕ := fun k ↦ (A.a k).toNat
  have ha : ∀ k, A.a k = a k := fun k ↦ (Int.toNat_of_nonneg (hAnn k)).symm
  have hR := (hII K ι).2.2 W 0 (Fin.elim0 : Fin 0 → HermLine ι) A (w j) a hW
    (fun i ↦ i.elim0) hA ha (hw j) hj
  have e : (Fin.snoc (α := fun _ ↦ HermLine ι) (Fin.elim0 : Fin 0 → HermLine ι) A : Fin 1 → HermLine ι) =
      ![A] := by
    funext i
    fin_cases i
    rfl
  have key : II K ι W 1 ![A] = recR (II K ι) W (Fin.elim0 : Fin 0 → HermLine ι) A (w j) := by
    rw [← e]
    exact hR
  rw [key, recR]
  have hsm : ∀ z ∈ mcPts W, ‖eval z (map (Int.castRingHom ℂ) (w j))‖ ≤ A.h z := fun z hz ↦
    hsmall j z ⟨hz.1, fun f hf ↦ hz.2 f (hPW hf)⟩
  refine sub_nonneg.mpr ((arInt_nonpos hsm).trans ?_)
  refine finsum_nonneg fun V ↦ finsum_nonneg fun hV ↦ ?_
  rw [if_neg (not_isHorizontal_of_mem_divSupp hW ⟨a, ha, hw j, hj⟩ hV)]
  have hg : (0 : ℝ) ≤ geoNum 0 V (fun i ↦ ((Fin.elim0 : Fin 0 → HermLine ι) i).a) := by
    unfold geoNum
    split_ifs <;> positivity
  exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hg (Real.log_natCast_nonneg _))
end SmallGenHeightsNonneg
end GroundTheory.Heights₂.Heights.HilbertSamuel
