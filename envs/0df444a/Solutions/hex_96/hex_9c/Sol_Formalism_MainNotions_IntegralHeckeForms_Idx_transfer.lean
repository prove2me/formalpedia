-- Prove2me | solution 1 for Formalism.MainNotions.IntegralHeckeForms.Idx.transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T14:45:14.397594+00:00
-- url     : https://prove2.me/submissions/2572af63-7edf-4e22-ace3-5ec7224d9a75

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_5f.hex_d2.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWCutOperator
import Definitions.hex_12.hex_1f.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWCentralIdempotentIntegral
import Definitions.hex_c0.hex_16.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWExportTransfer
import Definitions.hex_e7.hex_f3.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWLengthBaseChange
import Definitions.hex_fb.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_GaloisEquivariantKeyFunction
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Theorems.hex_6f.hex_27.Thm_Formalism_MainNotions_IntegralHeckeForms_Idx_relLen_ne_top
import Theorems.hex_01.hex_d7.Thm_Formalism_MainNotions_IntegralHeckeForms_Idx_sIdx_diff
import Theorems.hex_82.hex_a5.Thm_Formalism_MainNotions_IntegralHeckeForms_Idx_sIdx_ext
import Theorems.hex_a6.hex_18.Thm_Formalism_MainNotions_IntegralHeckeForms_Idx_baseChange_eq_ext
import Theorems.hex_6e.hex_18.Thm_Formalism_MainNotions_IntegralHeckeForms_Idx_isLatIn_ext
import Theorems.hex_a8.hex_c5.Thm_Formalism_MainNotions_IntegralHeckeForms_Idx_gk_apply
import Theorems.hex_e0.hex_6f.Thm_Formalism_MainNotions_IntegralHeckeForms_Idx_gk_isBaseChange
import Theorems.hex_87.hex_8f.Thm_Formalism_MainNotions_IntegralHeckeForms_Idx_ext_gk
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_09.hex_39.Thm_Formalism_IrreducibleCountingLemmas_TW_Idx_relLen_ne_top
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open scoped TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.IntegralHeckeForms
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
  {X : NTw D.R D.host D.what₂ D.LL0 N} (Y : NExp D.R D.host D.what₂ D.LL0 N X)
open Formalism.MainNotions.IntegralHeckeForms.Idx
open Formalism.IrreducibleCountingLemmas.TW (relLen)
open Formalism.MainNotions.IntegralHeckeForms (IsLatIn lenR)
open scoped TensorProduct
variable {O Ok O' Fm : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [CommRing Ok] [IsDomain Ok] [IsDiscreteValuationRing Ok] [CommRing O'] [IsDomain O']
  [IsDiscreteValuationRing O'] [Algebra O Ok] [Algebra Ok O'] [Algebra O O'] [IsScalarTower O Ok O']
  [AddCommGroup Fm] [Module O Fm]
namespace Formalism.MainNotions.IntegralHeckeForms.Idx
theorem _root_.solution (h1 : Function.Injective (algebraMap O Ok)) [Module.Finite O Ok]
    (h2 : Function.Injective (algebraMap Ok O')) [Module.Finite Ok O'] (l : ℕ)
    {B T V : Submodule O Fm} {Tψ : Submodule Ok (Ok ⊗[O] Fm)} (hB : IsLatIn B V) (hT : IsLatIn T V)
    (hTψ : IsLatIn Tψ (V.baseChange Ok)) (e : ℝ)
    (h : Formalism.MainNotions.IntegralHeckeForms.sIdx l (B.baseChange Ok) Tψ ≤ Formalism.MainNotions.IntegralHeckeForms.sIdx l B T + e)
    {M : Submodule O' (O' ⊗[O] Fm)} (hM : IsLatIn M (V.baseChange O')) :
    Formalism.MainNotions.IntegralHeckeForms.sIdx l M (Submodule.span O'
              ((LinearMap.rTensor Fm (IsScalarTower.toAlgHom O Ok O').toLinearMap) '' (Tψ : Set (Ok ⊗[O] Fm)))) ≤
      Formalism.MainNotions.IntegralHeckeForms.sIdx l M (T.baseChange O') + e := by
  have h3 : Function.Injective (algebraMap O O') := by
    rw [IsScalarTower.algebraMap_eq O Ok O']
    exact h2.comp h1
  have : Module.Finite O O' := Module.Finite.trans Ok O'
  have hT1 : Submodule.span O'
      ((LinearMap.rTensor Fm (IsScalarTower.toAlgHom O Ok O').toLinearMap) '' (Tψ : Set (Ok ⊗[O] Fm))) =
      ext O' (gk O Ok O' Fm) Tψ := by
    unfold ext
    rw [Set.image_congr fun t _ => (gk_apply (O' := O') t).symm]
  rw [hT1]
  have lB' : IsLatIn (B.baseChange O') (V.baseChange O') := by
    rw [baseChange_eq_ext, baseChange_eq_ext]; exact isLatIn_ext h3 _ hB
  have lT2 : IsLatIn (T.baseChange O') (V.baseChange O') := by
    rw [baseChange_eq_ext, baseChange_eq_ext]; exact isLatIn_ext h3 _ hT
  have lBk : IsLatIn (B.baseChange Ok) (V.baseChange Ok) := by
    rw [baseChange_eq_ext, baseChange_eq_ext]; exact isLatIn_ext h1 _ hB
  have lT1 : IsLatIn (ext O' (gk O Ok O' Fm) Tψ) (V.baseChange O') := by
    rw [← ext_gk (Ok := Ok) V]; exact isLatIn_ext h2 _ hTψ
  have d := sIdx_diff l hM lB' lT2 lT1
  have e1 : Formalism.MainNotions.IntegralHeckeForms.sIdx l (B.baseChange O') (T.baseChange O') = Formalism.MainNotions.IntegralHeckeForms.sIdx l B T := by
    rw [baseChange_eq_ext, baseChange_eq_ext]
    exact sIdx_ext (TensorProduct.isBaseChange O Fm O') h3 l (relLen_ne_top hB hT) (relLen_ne_top hT hB)
  have e2 : Formalism.MainNotions.IntegralHeckeForms.sIdx l (B.baseChange O') (ext O' (gk O Ok O' Fm) Tψ) =
      Formalism.MainNotions.IntegralHeckeForms.sIdx l (B.baseChange Ok) Tψ := by
    rw [← ext_gk (Ok := Ok) B]
    exact sIdx_ext gk_isBaseChange h2 l (relLen_ne_top lBk hTψ) (relLen_ne_top hTψ lBk)
  rw [e1, e2] at d
  linarith
end Formalism.MainNotions.IntegralHeckeForms.Idx
