-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.locDual_holds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:06:45.524618+00:00
-- url     : https://prove2.me/submissions/84bae229-341a-492c-a791-b9773220ac63

import Definitions.hex_a4.hex_fc.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_Clause3Asc
import Definitions.hex_96.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductTransposeInverseDualReverse
import Definitions.hex_7d.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContragredientProductIrreducible
import Definitions.hex_e5.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualClassInvolutive
import Definitions.hex_aa.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandKazhdanContragredient
import Definitions.hex_d0.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TransposeInverseInvolutionApply
import Definitions.hex_de.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLanglandsOfIrreducibleAdmissible
import Definitions.hex_b9.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothIterPhi
import Definitions.hex_fe.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmoothContragredientIrreducibleAndReflexive
import Definitions.hex_c7.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOpenNormalisedSubgroupSubset
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_57.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitarisableOfIsSpehOne
import Definitions.hex_5f.hex_76.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PLocDual
import Theorems.hex_8c.hex_be.Thm_PositivityTheory_Rg_Rs_PLocDual_exists_surjective_rev
import Theorems.hex_b1.hex_c0.Thm_PositivityTheory_Rg_Rs_PLocDual_prodIrr_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL Zc Zc.Cos
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs
set_option maxHeartbeats 2000000
open PLocDual
theorem solution : LocDual := by
  intro k _ _ _ _ _ N d x σ' _ _ hd f hf
  obtain ⟨hd', g, hg⟩ := exists_surjective_rev (fun i : Fin d => spehFactor x d i.rev) hd σ' f hf
  have e : (fun a : Fin d => spehFactor x d (Fin.rev (Fin.rev a))) = spehFactor x d :=
    funext fun a => by rw [Fin.rev_rev]
  have hd'' : ∑ i, (spehFactor x d i).1 = N := by simpa only [Fin.rev_rev] using hd'
  obtain ⟨E⟩ := prodIrr_congr e hd' hd''
  exact ⟨hd'', g.comp E.symm.toIntertwiningMap, hg.comp E.symm.toLinearEquiv.surjective⟩
