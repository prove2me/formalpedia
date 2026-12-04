-- Prove2me | solution 1 for GlobalTheory.CompRed.indep_of_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:59:51.142877+00:00
-- url     : https://prove2.me/submissions/2f8b08aa-4bfe-4271-8aa2-ae08cc7dbadf

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_d4.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TypeOrthOfAvTied
import Definitions.hex_e8.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDimensionalForms
import Definitions.hex_ab.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryCongruenceConjContainsCongruence
import Definitions.hex_96.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothAdmissibleUnitaryMemSupIsotypicParts
import Definitions.hex_5c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassSumEqConstMulPeterssonStatement
import Definitions.hex_56.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDoubleCosetsDefiniteUnitaryMaximalLevelStatement
import Definitions.hex_5e.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgWtExistsInvFormStatement
import Definitions.hex_fb.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeSpacesOrthogonalOfClassSumInner
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.CompRed
open GlobalTheory.CoefDuty
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ (GQ L n) W}
namespace GlobalTheory.CompRed
theorem _root_.solution {M : Type} [AddCommGroup M] [Module ℂ M] (B : M → M →ₗ[ℂ] ℂ) {ι : Type*}
    (t : ι → Submodule ℂ M) (hpos : ∀ i, ∀ x ∈ t i, B x x = 0 → x = 0)
    (horth : ∀ i j, i ≠ j → ∀ x ∈ t i, ∀ y ∈ t j, B x y = 0) : iSupIndep t := by
  rw [iSupIndep_def]
  intro i
  rw [disjoint_iff_inf_le]
  rintro x ⟨hx1, hx2⟩
  have hle : (⨆ (j) (_ : j ≠ i), t j) ≤ LinearMap.ker (B x) :=
    iSup₂_le fun j hj y hy => horth i j (Ne.symm hj) x hx1 y hy
  exact (Submodule.mem_bot ℂ).2 (hpos i x hx1 (hle hx2))
end GlobalTheory.CompRed
