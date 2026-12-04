-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.dp_of_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T16:02:58.091528+00:00
-- url     : https://prove2.me/submissions/5dc482da-1c34-46e4-993e-d11862a1eec7

import Mathlib
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_d2.hex_db.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatFinal
import Definitions.hex_58.hex_48.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_ChainOf
import Definitions.hex_2c.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLatticeBoundIntegersStatement
import Definitions.hex_40.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AcrisMemLatticeSubStatement
import Definitions.hex_14.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FontaineLatticeDpowClosedStatement
import Definitions.hex_b6.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaloisPreservesTPowerSpanStatement
import Definitions.hex_02.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaloisPreservesLatticeSubStatement
import Definitions.hex_ee.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeSubReductionMemStatement
import Definitions.hex_31.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelLatticeBaseStatement
import Definitions.hex_bb.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelToBSurjectiveStatement
import Definitions.hex_8e.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelToBEqZeroIffTPowDvdStatement
import Definitions.hex_1b.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelToBAlgebraMapFieldStatement
import Definitions.hex_66.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelIdealEqMapStatement
import Definitions.hex_26.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelIotaAlgebraMapIntegersStatement
import Definitions.hex_12.hex_75.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelIotaLamEqToBStatement
import Definitions.hex_17.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelToBGaloisEquivariantStatement
import Definitions.hex_95.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelLamGaloisEquivariantStatement
import Definitions.hex_8b.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelGaloisFixesIntegersStatement
import Definitions.hex_1a.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelGaloisIsDPMorphismStatement
import Definitions.hex_6e.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelGaloisFixesFieldStatement
import Definitions.hex_65.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelFiltrationSpanTPowStatement
import Definitions.hex_2f.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelSystemTransitionGaloisAStatement
import Definitions.hex_27.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelSystemTransitionGaloisBStatement
import Definitions.hex_a8.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelSystemTransitionIsDPMorphismStatement
import Definitions.hex_24.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniquePeriodOfCompatibleStatement
import Definitions.hex_d1.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelXiMemIdealAndThetaCompatStatement
import Definitions.hex_29.hex_9d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_LatLink
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open Pb Pb.Lat
namespace CrystallineSemistableComparison.HT
theorem _root_.solution {K A B A' B' : Type} [Field K] [CharZero K] [CommRing A] [CommRing B] [CommRing A'] [CommRing B'] [Algebra K B']
    {I : Ideal A} {I' : Ideal A'} {J : Ideal B} {J' : Ideal B'} (δ : DividedPowers J) (δ' : DividedPowers J') (ι : A →+* B)
    (ι' : A' →+* B') (s : A →+* A') (g : B →+* B') (hJ : J = I.map ι) (hJ' : J' = I'.map ι') (hs : I.map s ≤ I')
    (h : ∀ a, g (ι a) = ι' (s a)) : IsDPMorphism δ δ' g := by
  have h1 : J.map g ≤ J' := by
    rw [hJ, hJ', Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
    intro a ha
    change g (ι a) ∈ I'.map ι'
    rw [h]
    exact Ideal.mem_map_of_mem _ (hs (Ideal.mem_map_of_mem _ ha))
  refine ⟨h1, fun {n} a ha => ?_⟩
  have hu : IsUnit (n.factorial : B') := by
    have := (isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 n.factorial_ne_zero) : IsUnit (n.factorial : K)).map (algebraMap K B')
    rwa [map_natCast] at this
  refine hu.mul_left_cancel ?_
  rw [δ'.factorial_mul_dpow_eq_pow (h1 (Ideal.mem_map_of_mem _ ha)), ← map_natCast g, ← map_mul, δ.factorial_mul_dpow_eq_pow ha, map_pow]
end CrystallineSemistableComparison.HT
