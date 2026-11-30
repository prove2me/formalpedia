-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EtaleLift.exists_etale_lift_of_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:34:09.371219+00:00
-- url     : https://prove2.me/submissions/e2fb549b-f136-4902-a59d-776455a03e3a

import Mathlib
import Definitions.hex_83.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubThickRees
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_64.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEtaleLiftOfSurjective
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EtaleLift
open TensorProduct
namespace GlobalTheory.CompanionTheory.EtaleLift
theorem _root_.solution {Q Qb : Type} [CommRing Q] [CommRing Qb] [Algebra Q Qb]
    (hs : Function.Surjective (algebraMap Q Qb))
    (A0 : Type) [CommRing A0] [Algebra Qb A0] [hE : Algebra.Etale Qb A0] :
    ∃ (D : Type) (_ : CommRing D) (_ : Algebra Q D), Algebra.Etale Q D ∧
      Nonempty (Qb ⊗[Q] D ≃ₐ[Qb] A0) := by
  obtain ⟨ι, σ, _, _, P, hP⟩ :=
    ((Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero (R := Qb) (S := A0)).mp hE).out
  classical
  have := Fintype.ofFinite σ
  have hsurj := MvPolynomial.map_surjective (σ := ι) (algebraMap Q Qb) hs
  choose g hg using fun j : σ => hsurj (P.relation j)
  let N := Algebra.PreSubmersivePresentation.naive (R := Q) (v := g) P.map P.map_inj
  let Nb := N.baseChange Qb
  have hrel : ∀ j, Nb.relation j = P.relation j := by
    intro j
    show MvPolynomial.map (algebraMap Q Qb) (g j) = P.relation j
    exact hg j
  have hker : RingHom.ker (MvPolynomial.aeval (R := Qb) Nb.val) =
      RingHom.ker (MvPolynomial.aeval (R := Qb) P.val) := by
    rw [← Algebra.Generators.ker_eq_ker_aeval_val, ← Algebra.Generators.ker_eq_ker_aeval_val,
      ← Nb.span_range_relation_eq_ker, ← P.span_range_relation_eq_ker]
    congr 1
    ext x
    simp [hrel]
  let e : Qb ⊗[Q] (MvPolynomial ι Q ⧸ Ideal.span (Set.range g)) ≃ₐ[Qb] A0 :=
    (Ideal.quotientKerAlgEquivOfSurjective Nb.aeval_val_surjective).symm.trans
      ((Ideal.quotientEquivAlgOfEq Qb hker).trans
        (Ideal.quotientKerAlgEquivOfSurjective P.aeval_val_surjective))
  have He : ∀ x, e (MvPolynomial.aeval (R := Qb) Nb.val x) = MvPolynomial.aeval (R := Qb) P.val x := by
    intro x
    have h1 : (Ideal.quotientKerAlgEquivOfSurjective Nb.aeval_val_surjective).symm
        (MvPolynomial.aeval (R := Qb) Nb.val x) = Ideal.Quotient.mk _ x := by
      rw [AlgEquiv.symm_apply_eq]; rfl
    simp only [e, AlgEquiv.trans_apply, h1, Ideal.quotientEquivAlgOfEq_mk]
    rfl
  have hM : Nb.jacobiMatrix = P.jacobiMatrix := by
    ext i j
    rw [Nb.jacobiMatrix_apply, P.jacobiMatrix_apply, hrel]
    rfl
  have hjacb : IsUnit Nb.jacobian := by
    have h2 : e Nb.jacobian = P.jacobian := by
      rw [Nb.jacobian_eq_jacobiMatrix_det, P.jacobian_eq_jacobiMatrix_det,
        Algebra.Generators.algebraMap_apply, Algebra.Generators.algebraMap_apply, hM]
      exact He _
    exact (isUnit_map_iff e _).mp (h2 ▸ P.jacobian_isUnit)
  have hjac : IsUnit ((1 : Qb) ⊗ₜ[Q] N.jacobian) := by
    rw [← Algebra.PreSubmersivePresentation.baseChange_jacobian]
    exact hjacb
  let L := Algebra.SubmersivePresentation.localizationAway (Localization.Away N.jacobian) N.jacobian
  let S : Algebra.SubmersivePresentation Q (Localization.Away N.jacobian) (Unit ⊕ ι) (Unit ⊕ σ) :=
    { __ := L.toPreSubmersivePresentation.comp N
      jacobian_isUnit := by
        rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
          Algebra.smul_def]
        exact (IsLocalization.Away.algebraMap_isUnit _).mul L.jacobian_isUnit }
  have hst : Algebra.IsStandardSmoothOfRelativeDimension 0 Q (Localization.Away N.jacobian) := by
    refine S.isStandardSmoothOfRelativeDimension ?_
    refine (Algebra.PreSubmersivePresentation.dimension_comp_eq_dimension_add_dimension
      L.toPreSubmersivePresentation N).trans ?_
    have hN : N.dimension = 0 := by rw [← hP]; rfl
    rw [hN]
    simp [Algebra.Presentation.dimension]
  exact ⟨Localization.Away N.jacobian, inferInstance, inferInstance, inferInstance,
    ⟨(tensorAwayEquiv N.jacobian hjac).symm.trans e⟩⟩
end GlobalTheory.CompanionTheory.EtaleLift
