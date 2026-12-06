-- Prove2me | solution 1 for GlobalTheory.EigRows.actsOnSph_sphEig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:46:32.483179+00:00
-- url     : https://prove2.me/submissions/fc781a06-e8d3-4a10-8ac0-8dd848f5523c

import Mathlib
import Definitions.hex_95.hex_a3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GoodIdempotentFixesMemGoodTypeSpace
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_bf.hex_f9.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_NHkRow
import Definitions.hex_d2.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalHeckeScalarOnSphericalVectors
import Definitions.hex_c9.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeEqSmulOfIsot
import Definitions.hex_ea.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowTypeHasSphericalHeckeEigensystem
import Definitions.hex_1e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoordLattice
import Definitions.hex_e8.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DivisorsAtInvDualLabelAndStabilizerMul
import Definitions.hex_de.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankWeightComponentEq
import Definitions.hex_a5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAnti
import Definitions.hex_f7.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelOperatorsAtPrimeOffLevelDatum
import Definitions.hex_68.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftLevelsGoodPrimesProperties
import Definitions.hex_c4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartConjMem
import Definitions.hex_3b.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGoodRowHeckeOfOcc
import Theorems.hex_dc.hex_87.Thm_GlobalTheory_RowEig_heckeOperator_eq_of_spherical
import Theorems.hex_b4.hex_e1.Thm_GlobalTheory_SphScalar_spherical_scalar
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EigRows
open scoped TensorProduct
open IsDedekindDomain NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Mult
open GlobalTheory.Hk3 (SphOp hyp)
open GlobalTheory.StdFrame (StdPsi)
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.IndefR.principalLevelFrame.instCMHostI
variable {D : D7} {V : HSp D} {n : ℕ}
namespace GlobalTheory.EigRows
theorem _root_.solution {hF : D.host.F = maximalRealSubfield D.host.E} {Q : principalLevelFrame.RowPsi V n} (hQ : StdPsi hF Q)
    (π : Formalism.L2.NG.FinTyp D.host.E n) (P : HeightOneSpectrum (𝓞 D.host.E)) (d : List ℤ) :
    ActsOnSph Q π P d (sphEig Q π P d) := by
  have h : ∃ a, ActsOnSph Q π P d a := by
    by_cases hB : ∃ B, SphOp V P d B
    · obtain ⟨B, hB⟩ := hB
      obtain ⟨a, ha⟩ := GlobalTheory.SphScalar.spherical_scalar hF Q hQ π P d B hB
      refine ⟨a, fun B' hB' x hx => ?_⟩
      rw [GlobalTheory.RowEig.heckeOperator_eq_of_spherical Q P d B' B hB' hB x hx.2]
      exact ha x hx.1 hx.2
    · exact ⟨0, fun B h => (hB ⟨B, h⟩).elim⟩
  unfold sphEig
  rw [dif_pos h]
  exact h.choose_spec
end GlobalTheory.EigRows
