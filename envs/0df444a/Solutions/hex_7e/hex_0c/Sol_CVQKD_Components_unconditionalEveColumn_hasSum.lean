-- Prove2me | solution 1 for CVQKD.Components.unconditionalEveColumn_hasSum
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:35:19.632485+00:00
-- url     : https://prove2.me/submissions/f897effa-0568-4e94-bc3b-1fd6b6fced5a

import Definitions.hex_e6.hex_ad.Def_CVQKD_Components_ActualABKernel
import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_e5.hex_18.Def_CVQKD_Components_MarginalFields
import Definitions.hex_c0.hex_48.Def_CVQKD_Components_OneCopyUnconditionalSpectrum
import Definitions.hex_49.hex_bb.Def_CVQKD_Components_RetainedDensity
import Definitions.hex_e7.hex_b8.Def_CVQKD_Components_Squeezing
import Definitions.hex_a1.hex_c9.Def_CVQKD_Components_SqueezingParameters
import Definitions.hex_8a.hex_25.Def_CVQKD_Components_TwoModeSpace
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_b2.hex_0c.Def_CVQKD_Fock_Separable
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_c2.hex_55.Def_CVQKD_Purification_EveAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_02.hex_c8.Def_CVQKD_Purification_PureMarginals
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Theorems.hex_c8.hex_2f.Thm_CVQKD_Components_componentVector_eveMarginal
import Theorems.hex_0f.hex_e1.Thm_CVQKD_Purification_eveBra_eveUnitary
import Theorems.hex_76.hex_bf.Thm_CVQKD_Purification_pureEveMarginal_eveUnitary
import Theorems.hex_33.hex_20.Thm_CVQKD_Purification_pureEveMarginal_hasSum

noncomputable section

/-! The actual unconditional one-copy Eve spectrum. The opposite marginal is
identified by full optical resolution; strictly zero columns are removed before
normalization, and no statement equates the two full kernel multiplicities. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open CVQKD
open CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

theorem solution (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    HasSum (fun k => rankOneHermitian (unconditionalEveColumn Λ k)) (eveMarginal 1 Λ) := by
  let V := squeezing (unconditionalSqueezing Λ) (unconditionalSqueezing_norm_lt_one Λ hΛ)
  let ψ := eveUnitary V.symm (componentVector 1 Λ)
  have hc (k : ℕ × ℕ) : ψ (twoOccupation k) = unconditionalEveColumn Λ k := by
    rw [← eveBra_occupationKet, ← twoModeBasis_eq_ket]
    change eveBra (twoModeBasis k) (eveUnitary V.symm (componentVector 1 Λ)) = _
    rw [eveBra_eveUnitary]
    rfl
  have h := twoOccupation.hasSum_iff.mpr (pureEveMarginal_hasSum ψ)
  change HasSum (fun k => rankOneHermitian (ψ (twoOccupation k))) (pureEveMarginal ψ) at h
  simp only [hc] at h
  dsimp only [ψ] at h
  rw [pureEveMarginal_eveUnitary, componentVector_eveMarginal 1 (by omega) Λ hΛ] at h
  exact h
