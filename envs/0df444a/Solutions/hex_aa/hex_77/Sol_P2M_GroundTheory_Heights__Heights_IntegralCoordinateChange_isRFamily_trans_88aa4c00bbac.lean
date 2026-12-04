-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IntegralCoordinateChange_isRFamily_trans_88aa4c00bbac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:59:28.694184+00:00
-- url     : https://prove2.me/submissions/185e76a9-2273-4d48-b75c-b61f8add8a7e

import Mathlib
import Definitions.hex_9a.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsIntCoordChange
import Definitions.hex_b6.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsIntCoordGeoNum
import Definitions.hex_40.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsIntCoordArInt
import Definitions.hex_ba.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialMultAt
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_d0.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PIntCoordChange
import Theorems.hex_a9.hex_a4.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordinateChange_isMultiHomog_subst_5ba8123b46bb
import Theorems.hex_60.hex_04.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordinateChange_isArithVar_comap_84a9ce80286e
import Theorems.hex_eb.hex_05.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordinateChange_isSmoothHerm_intCoordLine_f77a15b990df
import Theorems.hex_e1.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordinateChange_line_tensor_6f725eff985e
import Theorems.hex_ad.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordinateChange_recR_trans_fb4c03a0aab3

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
    {I : Ideal (MRing (dualBlocks T₂)) → (n : ℕ) → (Fin n → ReciprocityTheory.ChartRestriction.G.Geo.HermLine (dualBlocks T₂)) → ℝ}
    (hIR : AI.I2.IsRFamily I) : AI.I2.IsRFamily (transFam A B hBA I) := by
  have hsn : ∀ (n : ℕ) (M : Fin n → ReciprocityTheory.ChartRestriction.G.Geo.HermLine (dualBlocks T))
      (N : ReciprocityTheory.ChartRestriction.G.Geo.HermLine (dualBlocks T)),
      (fun j => intCoordLine B ⟨A, hBA⟩
          (Fin.snoc (α := fun _ => ReciprocityTheory.ChartRestriction.G.Geo.HermLine (dualBlocks T)) M N j)) =
        Fin.snoc (α := fun _ => ReciprocityTheory.ChartRestriction.G.Geo.HermLine (dualBlocks T₂))
          (fun j => intCoordLine B ⟨A, hBA⟩ (M j)) (intCoordLine B ⟨A, hBA⟩ N) :=
    fun n M N => Fin.comp_snoc (intCoordLine B ⟨A, hBA⟩) M N
  refine ⟨fun Q n M Ab Bb hQ hM hA hB => ?_, fun Q n M Ab s a hQ hM hA ha hs hsQ => ?_⟩
  · unfold transFam
    rw [hsn, hsn, hsn, line_tensor]
    exact hIR.1 _ n _ _ _ (isArithVar_comap hAB hBA hQ)
      (fun j => isSmoothHerm_intCoordLine _ _ (hM j)) (isSmoothHerm_intCoordLine _ _ hA)
      (isSmoothHerm_intCoordLine _ _ hB)
  · show I (Q.comap (intCoordSubst A)) (n + 1) (fun j => intCoordLine B ⟨A, hBA⟩
        (Fin.snoc (α := fun _ => ReciprocityTheory.ChartRestriction.G.Geo.HermLine (dualBlocks T)) M Ab j)) =
      Geo.recR (transFam A B hBA I) Q M Ab s
    rw [hsn, ← recR_trans hAB hBA hG hI I Q n M Ab s hQ hM hA ⟨a, ha, hs, hsQ⟩]
    refine hIR.2 _ n _ _ (intCoordSubst B s) a (isArithVar_comap hAB hBA hQ)
      (fun j => isSmoothHerm_intCoordLine _ _ (hM j)) (isSmoothHerm_intCoordLine _ _ hA) ha
      (isMultiHomog_subst B hs) fun h => hsQ ?_
    rw [Ideal.mem_comap, subst_subst hAB] at h
    exact h
end GroundTheory.Heights₂.Heights.IntegralCoordinateChange
