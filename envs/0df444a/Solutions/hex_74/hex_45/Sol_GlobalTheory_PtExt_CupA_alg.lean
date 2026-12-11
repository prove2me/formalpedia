-- Prove2me | solution 1 for GlobalTheory.PtExt.CupA.alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T20:58:38.844574+00:00
-- url     : https://prove2.me/submissions/f66a5ea8-0614-46ef-ba99-610885562ead

import Mathlib
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
import Definitions.hex_7b.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTangentVectorContractionTwoCochainProductStatement
import Definitions.hex_c9.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointWithZeroSecondCoordLeftCompSnd
import Theorems.hex_5c.hex_86.Thm_P2M_GlobalTheory_PtExt_CupA_snd_epsHom__c8395915e230
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct WithConv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB RigLB CubicalStr Theta thφ thε thK x3)
open GlobalTheory GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PDiv GlobalTheory.PtExt
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PtExt GlobalTheory.PtExt.CupA
variable {R : Type} [CommRing R] {A B : Over (Sp R)} [GrpObj A] [GrpObj B]
namespace GlobalTheory.PtExt.CupA
theorem _root_.solution {D D' : Type} [CommRing D] [Algebra R D] [CommRing D'] [Algebra R D'] (φ : D →ₐ[R] D') (t : R)
    (Ae Ai As Bi : DualNumber D) (Bτ Bi' Bs' Ab Ae' X1 X2 X3 X4 Y1 Y2 W : DualNumber D') (Aa fvv fvt C' Z : D') (C : D)
    (hX1 : X1 = epsHom φ As) (hX2 : X2 = TrivSqZeroExt.inl Aa) (hX3 : X3 = epsHom φ Ai) (hX4 : Ab = X4)
    (hY1 : Y1 = TrivSqZeroExt.inl Aa) (hY2 : Y2 = epsHom φ Ae) (hW : W = epsHom φ Bi) (hZ : Z = φ C)
    (hfvt : fvt = (-t) • fvv)
    (hAs : As = Ae + Ai) (hAb : Y1 + Ae' = Y2 + Ab) (hAa : fvv + C' = Z + Aa)
    (hBτ : Bi' = W + Bτ) (hBs : Bs' - Bi' = TrivSqZeroExt.inr (algebraMap R D' t)) :
    (X1 * Bτ - X2 * Bs' - X3 * Bτ + X4 * Bi').snd + -fvt =
      ((Ae' * Bi').snd - algebraMap R D' t * C') - φ ((Ae * Bi).snd - algebraMap R D t * C) := by
  subst hX1 hX2 hX3 hX4 hY1 hY2 hW hZ hfvt
  have h1 : epsHom φ As = epsHom φ Ae + epsHom φ Ai := by rw [hAs, map_add]
  have key : epsHom φ As * Bτ - TrivSqZeroExt.inl Aa * Bs' - epsHom φ Ai * Bτ + Ab * Bi' =
      Ae' * Bi' - epsHom φ (Ae * Bi) - TrivSqZeroExt.inl Aa * TrivSqZeroExt.inr (algebraMap R D' t) := by
    rw [map_mul]
    linear_combination Bτ * h1 - Bi' * hAb - epsHom φ Ae * hBτ - TrivSqZeroExt.inl Aa * hBs
  rw [key, TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_sub, snd_epsHom', TrivSqZeroExt.inl_mul_inr,
    TrivSqZeroExt.snd_inr, smul_eq_mul, map_sub, map_mul, AlgHom.commutes, Algebra.smul_def, map_neg]
  linear_combination (algebraMap R D' t) * hAa
end GlobalTheory.PtExt.CupA
