-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.bk_vanish1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:12:10.46958+00:00
-- url     : https://prove2.me/submissions/1af2b80e-f013-467d-a3c2-0d7f814efbde

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_36.hex_b9.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_exists_residue_field_factor
import Theorems.hex_cc.hex_00.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_residue_zero_mem_order_one
import Theorems.hex_10.hex_64.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_sum_ite_first_columns
import Theorems.hex_1d.hex_5e.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_subst_twisted_row_even
import Theorems.hex_ab.hex_dd.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_residue_integral_primal_row
import Theorems.hex_d4.hex_54.Thm_Formalism_CountingSumsFrames_Top_keyVanish
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
variable {p n' : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra (WF p n') O] {k r : ℕ}
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (S : UniformizedDVR p O) (hrk : r ≤ k) (hn : Even n') (g : Matrix (Fin k) (Fin k) (WF p n'))
    {g' : Matrix (Fin k) (Fin k) (WF p n')} (hg : IsGLW g) (hg' : IsGLW g') (aZ : Fin (r + 1) → ℤ)
    (hev : ∀ l, Even (aZ l)) (An : Fin (r + 1) → ℕ)
    (hAn : ∀ l, ∃ t : ℕ, An l = (aZ l % (n' : ℤ)).toNat + n' * t) (Sn : ℕ) (hle : ∀ l, An l ≤ Sn)
    (cols : Fin (r + 1) → Fin k) :
    InWj S.w (subst p n' O S.w n' r g'
      (Matrix.of fun l c' : Fin (r + 1) => xg p n' O n' g (aZ l) (cols c') ^ p ^ (Sn - An l)).det) 1 := by
  have hφ : ((IsLocalRing.residue O).comp (algebraMap (WF p n') O)) (p : WF p n') = 0 := by
    rw [RingHom.comp_apply, map_natCast, IsLocalRing.residue_eq_zero_iff]
    exact S.p_mem
  obtain ⟨ι, hι⟩ := exists_residue_field_factor _ hφ
  have hι' : ∀ x, ι (WittVector.constantCoeff x) = IsLocalRing.residue O (algebraMap (WF p n') O x) := hι
  have h1 : subst p n' O S.w n' r g'
      (Matrix.of fun l c' : Fin (r + 1) => xg p n' O n' g (aZ l) (cols c') ^ p ^ (Sn - An l)).det =
      MvPolynomial.map (algebraMap O (KK O))
        (Matrix.of fun l c' : Fin (r + 1) => integralPrimalRow p n' O S.w r (g'⁻¹ * g) (aZ l) (cols c') ^ p ^ (Sn - An l)).det := by
    rw [AlgHom.map_det, RingHom.map_det]
    refine congrArg Matrix.det (Matrix.ext fun l c' => ?_)
    show subst p n' O S.w n' r g' (xg p n' O n' g (aZ l) (cols c') ^ p ^ (Sn - An l)) =
      MvPolynomial.map (algebraMap O (KK O)) (integralPrimalRow p n' O S.w r (g'⁻¹ * g) (aZ l) (cols c') ^ p ^ (Sn - An l))
    rw [map_pow, map_pow, subst_twisted_row_even S.w r g hg' hn _ (hev l)]
  rw [h1]
  apply residue_zero_mem_order_one
  have : CharP (FF O) p := charP_of_injective_ringHom ι.injective p
  apply IsFractionRing.injective (MvPolynomial (TV n' k) (FF O)) (FractionRing (MvPolynomial (TV n' k) (FF O)))
  rw [map_zero, RingHom.map_det, RingHom.map_det]
  have hunit : IsUnit ((g'⁻¹ * g).map ((algebraMap (MvPolynomial (TV n' k) (FF O))
      (FractionRing (MvPolynomial (TV n' k) (FF O)))).comp ((C : FF O →+* MvPolynomial (TV n' k) (FF O)).comp
        (ι.comp (WittVector.constantCoeff : WF p n' →+* GaloisField p n'))))).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    refine IsUnit.map _ ?_
    rw [Matrix.det_mul]
    exact IsUnit.mul (Matrix.isUnit_nonsing_inv_det _ hg') hg
  have key := ((Formalism.CountingSumsFrames.Top.keyVanish p (FractionRing (MvPolynomial (TV n' k) (FF O))) r k _ hunit Sn).1 An
    (fun l i => if r ≤ i.val then 0 else algebraMap (MvPolynomial (TV n' k) (FF O))
      (FractionRing (MvPolynomial (TV n' k) (FF O))) (X (posOf n' (aZ l), i))) cols hle
    (fun l i hi => if_pos hi))
  rw [← key]
  refine congrArg Matrix.det (Matrix.ext fun l c' => ?_)
  obtain ⟨t, ht⟩ := hAn l
  show algebraMap (MvPolynomial (TV n' k) (FF O)) (FractionRing (MvPolynomial (TV n' k) (FF O)))
      (MvPolynomial.map (IsLocalRing.residue O)
        (integralPrimalRow p n' O S.w r (g'⁻¹ * g) (aZ l) (cols c') ^ p ^ (Sn - An l))) = _
  rw [map_pow, map_pow, residue_integral_primal_row S hrk (g'⁻¹ * g) (aZ l) (cols c') ι hι' (An l) t ht, Matrix.of_apply]
  congr 1
  rw [Matrix.vecMul, dotProduct, map_sum, ← sum_ite_first_columns hrk (fun b' : Fin k =>
    algebraMap (MvPolynomial (TV n' k) (FF O)) (FractionRing (MvPolynomial (TV n' k) (FF O)))
      (X (posOf n' (aZ l), b') * C (ι (WittVector.constantCoeff ((g'⁻¹ * g) b' (cols c')))) ^ p ^ An l))]
  refine Finset.sum_congr rfl fun b' _ => ?_
  split_ifs with hb
  · rw [zero_mul]
  · rw [map_mul, map_pow]
    rfl
end Formalism.MainNotions.G.WittFrameLocaliserOrders
