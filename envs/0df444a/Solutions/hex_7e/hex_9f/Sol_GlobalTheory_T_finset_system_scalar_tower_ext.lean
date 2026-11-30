-- Prove2me | solution 1 for GlobalTheory.T.finset_system_scalar_tower_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:04:29.285867+00:00
-- url     : https://prove2.me/submissions/5fc054e5-3b27-45ab-a214-1330715aaf6a

import Mathlib
import Definitions.hex_5a.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsetSystemScalarTowerExt
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_09.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsetSystemScalarTowerExtStatement
import Theorems.hex_f0.hex_2c.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_ExFlat_exP_flat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison.Onto GlobalTheory.CompanionTheory.SurjectionOntoH4
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {B A : Type} [CommRing B] [CommRing A] [Algebra B A] [Module.Flat B A] {ι : Type} [DecidableEq ι] [Fintype ι] (M N : Finset ι → Type) [∀ S, AddCommGroup (M S)] [∀ S, Module B (M S)] [∀ S, AddCommGroup (N S)] [∀ S, Module A (N S)] [∀ S, Module B (N S)] [∀ S, IsScalarTower B A (N S)] (r : ∀ {S T : Finset ι}, S ⊆ T → M S → M T), (∀ {S T : Finset ι} (h : S ⊆ T), IsLinearMap B (r h)) → ∀ (r' : ∀ {S T : Finset ι}, S ⊆ T → N S → N T), (∀ {S T : Finset ι} (h : S ⊆ T), IsLinearMap A (r' h)) → ∀ (ψ : ∀ S, M S →ₗ[B] N S), (∀ S, IsBaseChange A (ψ S)) → (∀ {S T : Finset ι} (h : S ⊆ T) x, r' h (ψ S x) = ψ T (r h x)) → ExP M r → ExP N r' := by
  first | exact @GlobalTheory.CompanionTheory.SurjectionOntoH4.ExFlat.exP_flat | exact GlobalTheory.CompanionTheory.SurjectionOntoH4.ExFlat.exP_flat | (intros; apply GlobalTheory.CompanionTheory.SurjectionOntoH4.ExFlat.exP_flat <;> assumption)
end _root_.GlobalTheory.T
