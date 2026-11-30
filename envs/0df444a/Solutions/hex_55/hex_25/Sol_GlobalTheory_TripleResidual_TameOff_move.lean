-- Prove2me | solution 1 for GlobalTheory.TripleResidual.TameOff.move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:44:10.100937+00:00
-- url     : https://prove2.me/submissions/237fcd22-ca18-4d0b-a8b3-23cab24fd757

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_43.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChebotarevDegreeOneIffCheb_897d6ff5a2cb8115
import Definitions.hex_58.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DepthZeroLabelsOfLabelLaws
import Definitions.hex_c4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InertiaTypePrimesOfAdmissible
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_40.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanRepMatrixEqTopOfAbsIrreducible
import Definitions.hex_31.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntSubMem
import Definitions.hex_71.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjPlMemPlacesOver
import Definitions.hex_b9.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaCompatibleConjugationRepresentation
import Definitions.hex_e2.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapPrimeToPartFbar
import Definitions.hex_f5.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpanEqTopOfTraceEq
import Definitions.hex_3b.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeneralAdmissibleOfIrreducibilityStmt
import Theorems.hex_3f.hex_03.Thm_GlobalTheory_TripleResidual_charpoly_conj_GL
import Theorems.hex_bf.hex_39.Thm_GlobalTheory_TripleResidual_wildAt_conj
import Theorems.hex_e2.hex_05.Thm_GlobalTheory_AntiRamConj_conjAut_mem_ine
import Theorems.hex_08.hex_f8.Thm_ReciprocityTheory_Gal_exists_smul_eq_of_isPlaceOver


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TripleResidual
open NumberField IsDedekindDomain Polynomial Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.TameLabels GlobalTheory.AntiRamConj GlobalTheory.TwistDet
open GlobalTheory.TypeLeaf (WildOne FrobDense)
open GlobalTheory.IndefiniteRowSideFullHecke.RayClassPrimeCounting (OnW IsBaseChange IsGaloisRepOf IsReduction Zbar GaloisReps GalE toFb)
open scoped Pointwise
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
namespace GlobalTheory.TripleResidual
namespace TameOff
theorem _root_.solution [IsAlgClosure E Ω] {K : Type} [Field K] {n : ℕ} {ρ : G E Ω →* GL (Fin n) K} {χ : G E Ω →* Kˣ}
    {A A' : ValuationSubring Ω} {v : HeightOneSpectrum (𝓞 E)} (hA : IsPlaceOver A v) (hA' : IsPlaceOver A' v)
    (h : TameOff ρ χ A) : TameOff ρ χ A' := by
  obtain ⟨g, hg⟩ := exists_smul_eq_of_isPlaceOver (F := E) hA hA'
  have e : moveVal g.toRingEquiv A = A' := by
    rw [← hg]
    ext x
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
    rfl
  subst e
  obtain ⟨h1, s, hs, h2⟩ := h
  refine ⟨fun u hu => ?_, g * s * g⁻¹,
    conjAut_mem_ine g.toRingEquiv (fun x => ⟨x, g.symm.commutes x⟩) hs, ?_⟩
  · have h3 := h1 (g⁻¹ * u * g) (wildAt_conj g.toRingEquiv (fun y => ?_) hu)
    · have e : u = g * (g⁻¹ * u * g) * g⁻¹ := by group
      rw [e, map_mul, map_mul, h3, mul_one, ← map_mul, mul_inv_cancel, map_one]
    · change u y = (g * (g⁻¹ * u * g) * g⁻¹) y
      congr 1
      group
  · rwa [charpoly_conj_GL, map_mul, map_mul, map_inv, mul_inv_cancel_comm]
end TameOff
end GlobalTheory.TripleResidual
