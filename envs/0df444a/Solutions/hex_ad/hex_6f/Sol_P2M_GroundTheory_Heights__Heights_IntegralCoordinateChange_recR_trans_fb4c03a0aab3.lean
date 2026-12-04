-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IntegralCoordinateChange_recR_trans_fb4c03a0aab3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:24:48.718223+00:00
-- url     : https://prove2.me/submissions/e7aee38d-0fc2-49b0-a8ed-5ac313626456

import Mathlib
import Definitions.hex_9a.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsIntCoordChange
import Definitions.hex_b6.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsIntCoordGeoNum
import Definitions.hex_40.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsIntCoordArInt
import Definitions.hex_ba.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialMultAt
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_d0.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PIntCoordChange
import Theorems.hex_60.hex_31.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordinateChange_subst_surjective_07a2525c9241
import Theorems.hex_3b.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordinateChange_isHorizontal_comap_168fb058e1a0
import Theorems.hex_3d.hex_8f.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordinateChange_charOf_comap_1bff396ff0b1
import Theorems.hex_2a.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordinateChange_multAt_comap_c45483a9c1cd
import Theorems.hex_3a.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordinateChange_sup_span_comap_1d5de29eafb9
import Theorems.hex_a8.hex_61.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordinateChange_divSupp_comap_c1047e1ae79c
import Theorems.hex_53.hex_76.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordinateChange_C_charOf_mem_561f64fd5ad7
import Theorems.hex_c5.hex_30.Thm_P2M_GroundTheory_Heights__Heights_Bridge_GeoNum_multAt_comap_fc3e2b0146c7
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.IntegralCoordinateChange
variable {T T₂ : Type} [Fintype T] [DecidableEq T] [Fintype T₂] [DecidableEq T₂]
namespace GroundTheory.Heights₂.Heights.IntegralCoordinateChange
theorem _root_.solution {A : Matrix T T₂ ℤ} {B : Matrix T₂ T ℤ} (hAB : A * B = 1) (hBA : B * A = 1)
    (hG : IntCoordGeoNum.Statement) (hI : IntCoordArInt.Statement)
    (I : Ideal (MRing (dualBlocks T₂)) → (n : ℕ) → (Fin n → ReciprocityTheory.ChartRestriction.G.Geo.HermLine (dualBlocks T₂)) → ℝ)
    (Q : Ideal (MRing (dualBlocks T))) (n : ℕ) (M : Fin n → ReciprocityTheory.ChartRestriction.G.Geo.HermLine (dualBlocks T))
    (Ab : ReciprocityTheory.ChartRestriction.G.Geo.HermLine (dualBlocks T)) (s : MRing (dualBlocks T)) (hQ : Geo.IsArithVar Q (n + 1))
    (hM : ∀ j, Geo.IsSmoothHerm (M j)) (hAb : Geo.IsSmoothHerm Ab) (hs : Geo.IsSectionOn Q Ab s) :
    Geo.recR I (Q.comap (intCoordSubst A)) (fun j => intCoordLine B ⟨A, hBA⟩ (M j))
        (intCoordLine B ⟨A, hBA⟩ Ab) (intCoordSubst B s) =
      Geo.recR (transFam A B hBA I) Q M Ab s := by
  have hinj : Set.InjOn (fun W : Ideal (MRing (dualBlocks T)) => W.comap (intCoordSubst A)) (Geo.divSupp Q s) :=
    fun W _ W' _ h => Ideal.comap_injective_of_surjective _ (subst_surjective hAB) h
  unfold Geo.recR
  rw [divSupp_comap hAB hBA, finsum_mem_image hinj, hI T T₂ A B hAB hBA Q n M Ab s hQ hM hAb hs]
  congr 1
  refine finsum_mem_congr rfl fun W hW => ?_
  have hWp : W.IsPrime := hW.1.1.1
  rw [sup_span_comap hAB hBA, multAt_comap hAB hBA _ _ hWp]
  congr 1
  by_cases hh : Geo.IsHorizontal W
  · rw [if_pos ((isHorizontal_comap A W).2 hh), if_pos hh]
    rfl
  · rw [if_neg (mt (isHorizontal_comap A W).1 hh), if_neg hh, charOf_comap]
    obtain ⟨hmp, hp, hdim⟩ := (Geo.divSuppArith Unit (dualBlocks T) Q n Ab s W hQ hs hW).2 hh
    rw [hG T T₂ A B hAB hBA W n (Geo.charOf W) hmp hp (C_charOf_mem W) hdim]
    rfl
end GroundTheory.Heights₂.Heights.IntegralCoordinateChange
