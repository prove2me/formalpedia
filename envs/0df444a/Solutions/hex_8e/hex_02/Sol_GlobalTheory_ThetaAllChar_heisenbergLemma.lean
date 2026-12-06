-- Prove2me | solution 1 for GlobalTheory.ThetaAllChar.heisenbergLemma
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:31:34.292098+00:00
-- url     : https://prove2.me/submissions/91b89f3f-9d02-4025-9a2f-f242ea3c0c83

import Mathlib
import Definitions.hex_ec.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasDerivAtAndIsTheta
import Definitions.hex_51.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalSymplecticPointsSelfAnnihilator
import Definitions.hex_c1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDescendPeriodicTrig
import Definitions.hex_72.hex_31.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierCoeffMulCharConvAndHasDerivAt
import Definitions.hex_c1.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeanPeriodicIndepOfCovolumeOne
import Definitions.hex_86.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SetIntegralPosOfPeriodicNonneg
import Definitions.hex_04.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AeZeroOfSmall
import Theorems.hex_55.hex_cc.Thm_GlobalTheory_AdelicMatrixLattice_lattice
import Theorems.hex_a6.hex_13.Thm_GlobalTheory_IndefiniteRowSideFullHecke_RealDirectionThetaNonzero_heisO_apply_zero
import Theorems.hex_be.hex_71.Thm_GlobalTheory_ThetaAllChar_isExpChar_of_isCharAF
import Theorems.hex_c9.hex_59.Thm_GlobalTheory_ThetaAllChar_isTheta_mul_star
import Theorems.hex_bd.hex_0a.Thm_GlobalTheory_ThetaAllChar_periodic_of_one
import Theorems.hex_57.hex_e1.Thm_GlobalTheory_mean_periodic_indep_of_covolume_one
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
open scoped TensorProduct ContDiff Topology NNReal ENNReal
open GlobalTheory GlobalTheory.ThetaAllChar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.WeilVacMove GlobalTheory.IndefiniteRowSideFullHecke.RealDirectionThetaNonzero
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
theorem solution (hψ : IsCharAF D.host.F ψ) (S T : HSp D) : HeisenbergLemma ψ S T := by
  intro μ μ' 𝓕 𝓕' hc hc' f f' hf hf'
  obtain ⟨h1, h2, h3, h4, h5, K, hK, hcov⟩ := GlobalTheory.AdelicMatrixLattice.lattice D T S
  have := h1
  have := h2
  have := h3
  have := h4
  have := h5
  have : BorelSpace (WO S T) := ⟨rfl⟩
  have hn := (isExpChar_of_isCharAF hψ).2.1
  have hΦ := isTheta_mul_star hn hf hf'
  obtain ⟨hμ, h𝓕, hv⟩ := hc
  obtain ⟨hμ', h𝓕', hv'⟩ := hc'

  have key := GlobalTheory.mean_periodic_indep_of_covolume_one (WO S T) (ratL T S) K hK hcov μ μ' 𝓕 𝓕' hμ h𝓕 hv hμ' h𝓕'
    hv' (f * star f') hΦ.cont (periodic_of_one hΦ)
  have key' := GlobalTheory.mean_periodic_indep_of_covolume_one (WO S T) (ratL T S) K hK hcov μ' μ 𝓕' 𝓕 hμ' h𝓕' hv' hμ h𝓕
    hv (f * star f') hΦ.cont (periodic_of_one hΦ)
  simp only [heisO_apply_zero]
  exact ⟨key.1, key'.1, key.2⟩
