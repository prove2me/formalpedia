-- Prove2me | solution 1 for Formalism.MainNotions.IntegralHeckeForms.Idx.sIdx_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:03:54.328069+00:00
-- url     : https://prove2.me/submissions/addfeb40-c374-4520-ac28-6aa60519df54

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_5f.hex_d2.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWCutOperator
import Definitions.hex_12.hex_1f.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWCentralIdempotentIntegral
import Definitions.hex_c0.hex_16.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWExportTransfer
import Definitions.hex_e7.hex_f3.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWLengthBaseChange
import Definitions.hex_fb.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_GaloisEquivariantKeyFunction
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Theorems.hex_1f.hex_0f.Thm_Formalism_MainNotions_IntegralHeckeForms_Idx_sIdx_eq
import Theorems.hex_04.hex_81.Thm_Formalism_MainNotions_IntegralHeckeForms_Idx_exists_ram
import Theorems.hex_c7.hex_f9.Thm_Formalism_MainNotions_IntegralHeckeForms_Idx_addVal_map
import Theorems.hex_58.hex_57.Thm_Formalism_MainNotions_IntegralHeckeForms_Idx_relLen_ext
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
variable {R R' W W' : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R']
  [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R W'] [Module R' W'] [IsScalarTower R R' W']
variable {ι : W →ₗ[R] W'}
variable (hι : IsBaseChange R' ι)
variable {ϖ : R} {ϖ' : R'} {u : R'ˣ} {e : ℕ}
include hι
namespace Formalism.MainNotions.IntegralHeckeForms.Idx
theorem _root_.solution (hinj : Function.Injective (algebraMap R R')) [Algebra.IsIntegral R R'] (l : ℕ)
    {M N : Submodule R W} (h1 : relLen M N ≠ ⊤) (h2 : relLen N M ≠ ⊤) :
    Formalism.MainNotions.IntegralHeckeForms.sIdx l (ext R' ι M) (ext R' ι N) = Formalism.MainNotions.IntegralHeckeForms.sIdx l M N := by
  obtain ⟨ϖ, ϖ', u, e, hϖ, hϖ', hu, he⟩ := exists_ram (R := R) (R' := R') hinj
  have : FaithfulSMul R R' := (faithfulSMul_iff_algebraMap_injective R R').mpr hinj
  have : Module.IsTorsionFree R R' := inferInstance
  have : Module.Flat R R' := inferInstance
  rw [sIdx_eq, sIdx_eq]
  unfold Formalism.IrreducibleCountingLemmas.TW.sIdx
  rw [relLen_ext hι hϖ hϖ' hu he h1, relLen_ext hι hϖ hϖ' hu he h2, ← map_natCast (algebraMap R R') l,
    addVal_map hϖ hϖ' hu, ENat.toNat_mul, ENat.toNat_mul, ENat.toNat_natCast]
  push_cast
  rw [← mul_sub, mul_div_mul_left _ _ (by exact_mod_cast he.ne')]
end Formalism.MainNotions.IntegralHeckeForms.Idx
