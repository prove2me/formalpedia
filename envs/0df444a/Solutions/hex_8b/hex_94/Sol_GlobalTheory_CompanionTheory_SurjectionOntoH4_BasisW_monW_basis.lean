-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SurjectionOntoH4.BasisW.monW_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T21:07:28.026442+00:00
-- url     : https://prove2.me/submissions/20ff0c77-8e50-4faa-9559-68fbd8c4c895

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_72.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonLNegOneEMul
import Definitions.hex_d2.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialFormsBasis
import Theorems.hex_27.hex_88.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_BasisW_lrBasis_apply
import Theorems.hex_2b.hex_31.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_BasisW_wedge_basis
import Theorems.hex_66.hex_d6.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_OmBasis_exists_basis_dl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4 GlobalTheory.CompanionTheory.SurjectionOntoH4.BasisW
open CrystallineSemistableComparison.Onto GlobalTheory.CompanionTheory.SurjectionOntoH4
variable {K : Type} [Field K] {n d : ℕ}
namespace GlobalTheory.CompanionTheory.SurjectionOntoH4.BasisW
theorem _root_.solution : ∀ {K : Type} [Field K] {n d : ℕ} (a : ℕ), ∃ b : Module.Basis (Gam n d × {D : Finset (E n d) // D.card = a}) K (Om K (Lr K n d) a), ∀ p, b p = monW K p.1 p.2 := by
  intro K _ n d a
  obtain ⟨bΩ, h⟩ := GlobalTheory.CompanionTheory.SurjectionOntoH4.OmBasis.exists_basis_dl (K := K) (n := n) (d := d)
  obtain ⟨c, hc⟩ := wedge_basis bΩ h a
  refine ⟨lrBasis.smulTower c, fun p => ?_⟩
  rw [Module.Basis.smulTower_apply, lrBasis_apply, hc]
  rfl
end GlobalTheory.CompanionTheory.SurjectionOntoH4.BasisW
