-- Prove2me | solution 1 for GlobalTheory.EigRows.exists_sphVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:30:27.549102+00:00
-- url     : https://prove2.me/submissions/b4b3fb86-c9e2-45f3-994b-7a6ca6dc5c0f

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
import Theorems.hex_89.hex_da.Thm_GlobalTheory_EigRows_fixed_of_full
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_d6.hex_31.Thm_GlobalTheory_IsotSph_hecke_eq_smul_of_isot
import Theorems.hex_92.hex_17.Thm_GlobalTheory_RowEig_sph_of_full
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
variable {Sp : D.what₂.Tau → SPar} {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} {M : DSModel V Sp}
  {J : Set (GA D V)} {χ : GA D V → ℂ} {Sb : Finset (HeightOneSpectrum (𝓞 D.host.F))}
namespace GlobalTheory.EigRows
theorem _root_.solution {hF : D.host.F = maximalRealSubfield D.host.E} {Q : principalLevelFrame.RowPsi V n} (hQ : StdPsi hF Q)
    {e : (GA D V → ℂ) →ₗ[ℂ] (GA D V → ℂ)} {π : Formalism.L2.NG.FinTyp D.host.E n} (h : principalLevelFrame.isotL θ Q M J χ e π ≠ ⊥)
    {P : HeightOneSpectrum (𝓞 D.host.E)} {d : List ℤ} {B : Finset (GA D V)} (hB : Hecke₂ V J χ Sb P d B) :
    ∃ x, IsSphVec Q π P x ∧ x ≠ 0 := by
  by_contra hn
  push_neg at hn
  obtain ⟨U, hU, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have key : ∀ a : ℂ, heckeOn M B U = a • U := fun a =>
    GlobalTheory.IsotSph.hecke_eq_smul_of_isot hF Q hQ θ M π P d B a (GlobalTheory.RowEig.sph_of_full hB)
      (fun x hx hf => by rw [hn x ⟨hx, hf⟩, map_zero, smul_zero]) U hU.2 (fixed_of_full hB hU.1.1)
  exact h0 (by rw [← one_smul ℂ U, ← key 1, key 0, zero_smul])
end GlobalTheory.EigRows
