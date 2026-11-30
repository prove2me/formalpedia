-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.BaseChange.exists_decomp_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:02:05.89265+00:00
-- url     : https://prove2.me/submissions/dfabadb5-fbd9-4fda-9b57-9c48b6e8009d

import Mathlib
import Definitions.hex_2e.hex_4d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPreFamilyOfLatticeFamilyTwo
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_9a.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDvrConeDimTrdeg
import Definitions.hex_51.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_NatDegreeMinpolyEqOfClosed
import Definitions.hex_6d.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModelOverDvrExtension
import Theorems.hex_89.hex_df.Thm_GlobalTheory_CompanionTheory_Ar_Num_BaseChange_linearIndependent_base
import Theorems.hex_30.hex_a4.Thm_GlobalTheory_CompanionTheory_Ar_Num_BaseChange_exists_decomp
import Theorems.hex_29.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_Num_BaseChange_pointConeMap_map
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.BaseChange
noncomputable section
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR
variable {O Ω O' Ω' : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Ω]
  [CharZero Ω] [Algebra O Ω] [CommRing O'] [IsDomain O'] [Algebra O O'] [Algebra.IsAlgebraic O O']
  [Field Ω'] [Algebra Ω Ω'] [Algebra O' Ω'] [Algebra O Ω'] [IsScalarTower O O' Ω']
  [IsScalarTower O Ω Ω'] {K : Type} {J : K → Type} (y : (Σ k, J k) → Ω)
namespace GlobalTheory.CompanionTheory.Ar.Num.BaseChange
theorem _root_.solution (hcl : IsIntegrallyClosedIn O Ω)
    (hinj : Function.Injective (algebraMap O' Ω')) (hOO' : Function.Injective (algebraMap O O'))
    {f : MvPolynomial (Σ k, J k) O'} (hf : f ∈ pointIdeal O' (fun v => algebraMap Ω Ω' (y v))) :
    ∃ (r : ℕ) (e : Fin r → O') (g : Fin r → MvPolynomial (Σ k, J k) O),
      (∀ i, g i ∈ pointIdeal O y) ∧
        f = ∑ i, C (e i) * MvPolynomial.map (algebraMap O O') (g i) := by
  obtain ⟨r, e, g, hli, hfe⟩ := exists_decomp hOO' f
  refine ⟨r, e, g, ?_, hfe⟩
  have hLI := linearIndependent_base hcl hinj hli
  have h0 : pointConeMap O' (fun v => algebraMap Ω Ω' (y v)) f = 0 := hf
  have hz : ∑ i, (C (algebraMap O' Ω' (e i)) : MvPolynomial K Ω') *
      MvPolynomial.map (algebraMap Ω Ω') (pointConeMap O y (g i)) = 0 := by
    rw [hfe, map_sum] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, pointConeMap_map]
    congr 1
    simp [pointConeMap, MvPolynomial.algebraMap_apply]
  intro i
  change pointConeMap O y (g i) = 0
  ext n
  have hn := congrArg (coeff n) hz
  simp only [coeff_sum, coeff_C_mul, coeff_map, coeff_zero] at hn
  have := Fintype.linearIndependent_iff.1 hLI (fun i => coeff n (pointConeMap O y (g i)))
    (by simpa [Algebra.smul_def, mul_comm] using hn) i
  simpa using this
end GlobalTheory.CompanionTheory.Ar.Num.BaseChange
