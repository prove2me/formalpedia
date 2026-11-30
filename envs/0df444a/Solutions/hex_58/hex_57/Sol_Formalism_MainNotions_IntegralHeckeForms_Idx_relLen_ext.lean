-- Prove2me | solution 1 for Formalism.MainNotions.IntegralHeckeForms.Idx.relLen_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:02:46.855286+00:00
-- url     : https://prove2.me/submissions/2cdfba1e-722e-40e7-9de7-540e4f8d1df0

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_5f.hex_d2.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWCutOperator
import Definitions.hex_12.hex_1f.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWCentralIdempotentIntegral
import Definitions.hex_c0.hex_16.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWExportTransfer
import Definitions.hex_e7.hex_f3.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWLengthBaseChange
import Definitions.hex_fb.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_GaloisEquivariantKeyFunction
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Theorems.hex_92.hex_24.Thm_Formalism_MainNotions_IntegralHeckeForms_Idx_relLen_sup
import Theorems.hex_b9.hex_8d.Thm_Formalism_MainNotions_IntegralHeckeForms_Idx_ext_sup
import Theorems.hex_06.hex_d0.Thm_Formalism_MainNotions_IntegralHeckeForms_Idx_relLen_ext_of_le
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e8.hex_1c.Thm_Formalism_IrreducibleCountingLemmas_TW_length_base_change_dvr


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
theorem _root_.solution (hϖ : Irreducible ϖ) (hϖ' : Irreducible ϖ')
    (hu : algebraMap R R' ϖ = (u : R') * ϖ' ^ e) (he : 0 < e) [Module.Flat R R']
    {M N : Submodule R W} (hfin : relLen M N ≠ ⊤) :
    relLen (ext R' ι M) (ext R' ι N) = (e : ℕ∞) * relLen M N := by
  rw [relLen_sup, ← ext_sup, relLen_ext_of_le hι le_sup_right, relLen_sup M N]
  rw [relLen_sup] at hfin
  exact Formalism.IrreducibleCountingLemmas.TW.length_base_change_dvr R R' ϖ ϖ' u e hϖ hϖ' hu he _ hfin
end Formalism.MainNotions.IntegralHeckeForms.Idx
