-- Prove2me | solution 1 for GlobalTheory.T.sphericalHeckeScalarOnTypeSpaces_all_places
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:36:45.594101+00:00
-- url     : https://prove2.me/submissions/e1f30c28-3bb0-40b5-8a1e-2db1894e3743

import Mathlib
import Definitions.hex_b0.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SphericalHeckeScalarOnTypeSpacesAllPlaces
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_71.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SphericalHeckeScalarOnTypeSpacesAllPlacesStatement
import Theorems.hex_f0.hex_91.Thm_GlobalTheory_HeckeScalarAll_heckeD_eq_of_fixed
import Theorems.hex_ef.hex_0a.Thm_GlobalTheory_HeckeScalarAll_not_bad
import Theorems.hex_83.hex_54.Thm_GlobalTheory_HeckeScalarAll_tN_isoTyp
import Theorems.hex_92.hex_f8.Thm_GlobalTheory_HeckeScalarAll_trivOutside_mono
import Theorems.hex_20.hex_49.Thm_GlobalTheory_T_finite_cosets_heckeSet_at_splitPlace_outside_level
import Theorems.hex_ef.hex_8c.Thm_GlobalTheory_T_splitPlace_heckeOperator_scalar_on_spherical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
noncomputable section
namespace GlobalTheory.HeckeScalarAll
open Formalism.L2.NG
theorem heckeScalar_all : ∀ (D : D7) (M : MtFam D), HeckeTied D M → AVTied D M → ∀ i : D.nd.Loc, HeckeScalar M i := by
  intro D M HT A i P w k s ϖ hw hcw hu _ _
  have hsB : s.v ∉ badPl D i := not_bad HT i hw s hcw
  obtain ⟨c, hc⟩ := GlobalTheory.T.splitPlace_heckeOperator_scalar_on_spherical D.host.E D.R.nV (M.loc i).wt (A.S i P) (A.irr i P) s ϖ k hu
  have hfinU := GlobalTheory.T.finite_cosets_heckeSet_at_splitPlace_outside_level D.host.E D.R.nV (Umax D.host.E D.R.nV) 1 ∅
    (fun κ _ => ⟨Iff.rfl, fun _ => rfl⟩) s ϖ k (by simp) hu
  refine ⟨c, fun y hy => ?_⟩
  have hfT : (M.loc i).real y ∈ NG.TypeSp (M.loc i).wt.ρ (M.loc i).J (M.loc i).χ := by
    rw [← (M.loc i).real_range]; exact ⟨y, rfl⟩
  have hfI : (M.loc i).real y ∈ NG.isoTyp (M.loc i).wt.ρ (A.S i P) := by
    rw [A.typeV] at hy; exact hy
  have hfix : ∀ κ ∈ Umax D.host.E D.R.nV, TrivOutside {s.v} κ →
      NG.rt D.host.E D.R.nV κ ((M.loc i).real y) = (M.loc i).real y := by
    intro κ hκ ht
    have ht' : TrivOutside (badPl D i)ᶜ κ := trivOutside_mono (Set.singleton_subset_iff.2 hsB) ht
    obtain ⟨h1, h2⟩ := HT.J_hyp i κ ht'
    have hJ : κ ∈ (M.loc i).J := h1.2 hκ
    have e := hfT.2 ⟨κ, hJ⟩
    rw [h2 hJ] at e
    simpa using e
  have e1 : NG.tN (M.loc i).J s ϖ k ((M.loc i).real y) = NG.tN (Umax D.host.E D.R.nV) s ϖ k ((M.loc i).real y) := by
    simp only [NG.tN]
    rw [heckeD_eq_of_fixed (M.loc i).J (M.loc i).χ (badPl D i) (HT.J_hyp i) s hsB ϖ k _ hfix]
  rw [e1]
  exact tN_isoTyp (A.irr i P) s ϖ k hfinU c hc _ hfI hfix
end GlobalTheory.HeckeScalarAll
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (M : MtFam D), HeckeTied D M → AVTied D M → ∀ i : D.nd.Loc, HeckeScalar M i := by
  first | exact @GlobalTheory.HeckeScalarAll.heckeScalar_all | exact GlobalTheory.HeckeScalarAll.heckeScalar_all | (intros; apply GlobalTheory.HeckeScalarAll.heckeScalar_all <;> assumption)
