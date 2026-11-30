-- Prove2me | solution 1 for GlobalTheory.TripleResidual.eq_one_of_wildAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:14:36.523768+00:00
-- url     : https://prove2.me/submissions/1c408d21-2cd7-4515-9ed1-e7e05de21286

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
import Theorems.hex_54.hex_cf.Thm_GlobalTheory_TameLabels_pow_eq_one_of_charpoly
import Theorems.hex_fb.hex_ed.Thm_GlobalTheory_mem_of_wild_of_pow_mem_open_normal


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
theorem _root_.solution [IsAlgClosure E Ω] {A : ValuationSubring Ω} {v : HeightOneSpectrum (𝓞 E)}
    (hA : IsPlaceOver A v) {l : ℕ} [Fact l.Prime] (hv : v ∉ placesOver E l) {K : Type} [Field K] [CharP K l] {n : ℕ}
    (ρ : G E Ω →* GL (Fin n) K) (ho : IsOpen (ρ.ker : Set (G E Ω))) {u : G E Ω} (hu : WildAt A u)
    (hc : ((ρ u : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).charpoly = (X - 1) ^ n) : ρ u = 1 := by
  refine GlobalTheory.mem_of_wild_of_pow_mem_open_normal _ _ A v hA ρ.ker inferInstance ho u (l ^ n) (fun hm => hv ?_) hu ?_
  · rw [Nat.cast_pow] at hm
    exact v.isPrime.mem_of_pow_mem _ hm
  · rw [MonoidHom.mem_ker, map_pow, Units.ext_iff, Units.val_pow_eq_pow_val]
    exact pow_eq_one_of_charpoly _ hc
end GlobalTheory.TripleResidual
