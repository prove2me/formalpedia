-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CassPush.mkQ_avg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:07:22.216658+00:00
-- url     : https://prove2.me/submissions/dcd32f4a-4ae2-4e61-af32-ebbc4b14a9a1

import Mathlib
import Definitions.hex_f3.hex_52.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_IsJointGenEig
import Definitions.hex_fc.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactFixedVectorProjectionStatement
import Definitions.hex_9c.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactGroupFiniteCosetRepsStatement
import Definitions.hex_17.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetVectorLiftDominant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep PositivityTheory.SphericalProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CassPush
variable {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.CompanionTheory.CassPush
theorem _root_.solution (W : Submodule ℂ V) (r : ℕ) (hr : 0 < r) (f : Fin r → V) (m : V ⧸ W)
    (h : ∀ i, W.mkQ (f i) = m) : W.mkQ (((r : ℂ)⁻¹) • ∑ i, f i) = m := by
  have hr' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  rw [map_smul, map_sum, Finset.sum_congr rfl (fun i _ => h i), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hr', one_smul]
end GlobalTheory.CompanionTheory.CassPush
