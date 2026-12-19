-- Prove2me | solution 1 for CVQKD.Discrete.amplitude_density
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:19:23.09804+00:00
-- url     : https://prove2.me/submissions/cd96f1c2-a745-40ab-a8b2-ee7655f9ea20

import Definitions.hex_e5.hex_18.Def_CVQKD_Components_MarginalFields
import Definitions.hex_fc.hex_43.Def_CVQKD_Discrete_Gaussian_Amplitude
import Definitions.hex_8a.hex_d7.Def_CVQKD_Discrete_Matching_Leakage
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_02.hex_c8.Def_CVQKD_Purification_PureMarginals
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Theorems.hex_39.hex_09.Thm_CVQKD_Purification_pureEveMarginal_inner

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {M E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem solution [Fintype M] [SeparableSpace E] (ψ : EveSpace (Occupation M) E) :
    operator (pureEveMarginal ψ) = (amplitude ψ) ∘L adjoint (amplitude ψ) := by
  ext u
  apply ext_inner_left ℂ
  intro v
  rw [pureEveMarginal_inner,comp_apply,← adjoint_inner_left,lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro d
  simp only [eveCoordinate_apply,amplitude_adjoint,RCLike.inner_apply,inner_conj_symm]
  ring
