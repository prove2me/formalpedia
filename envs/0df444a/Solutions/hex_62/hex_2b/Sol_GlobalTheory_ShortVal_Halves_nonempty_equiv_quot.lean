-- Prove2me | solution 1 for GlobalTheory.ShortVal.Halves.nonempty_equiv_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:40:03.87488+00:00
-- url     : https://prove2.me/submissions/07734001-035d-4b4c-8c81-d54e9824e6d8

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_3e.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_ZeroNotAdmissibleOfRankPos
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_b5.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsQuotEquiv
import Definitions.hex_ca.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HalvesFreeAndAdjoint
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShortVal GlobalTheory.ShortVal.Halves
open scoped TensorProduct
namespace GlobalTheory.ShortVal.Halves
theorem _root_.solution {R N : Type} [CommRing R] [IsDomain R] [AddCommGroup N] [Module R N]
    [Module.Finite R N] [Module.Projective R N] (I : Ideal R) [Finite (R ⧸ I)] (r : ℕ)
    (hr : Module.finrank R N = r) :
    Nonempty ((N ⧸ (I • ⊤ : Submodule R N)) ≃ₗ[R] (Fin r → R ⧸ I)) := by
  classical
  haveI : Module.Flat R N := inferInstance
  have hrk : ∀ P : MaximalSpectrum (R ⧸ I),
      Module.finrank ((R ⧸ I) ⧸ P.1) (((R ⧸ I) ⧸ P.1) ⊗[R ⧸ I] ((R ⧸ I) ⊗[R] N)) = r := by
    intro P
    letI := Ideal.Quotient.field P.1
    rw [(TensorProduct.AlgebraTensorModule.cancelBaseChange R (R ⧸ I) ((R ⧸ I) ⧸ P.1)
      ((R ⧸ I) ⧸ P.1) N).finrank_eq]
    let p₀ : PrimeSpectrum ((R ⧸ I) ⧸ P.1) := ⟨⊥, Ideal.isPrime_bot⟩
    have h1 := congrFun (Module.rankAtStalk_eq_finrank_of_free (R := (R ⧸ I) ⧸ P.1)
      (M := ((R ⧸ I) ⧸ P.1) ⊗[R] N)) p₀
    have h2 := Module.rankAtStalk_baseChange (R := R) (M := N) (S := (R ⧸ I) ⧸ P.1) p₀
    have h3 := (Ideal.finrank_fiber_eq_rankAtStalk (M := N)
      (p₀.comap (algebraMap R ((R ⧸ I) ⧸ P.1))).asIdeal).symm.trans
      (Ideal.finrank_fiber_eq_finrank (M := N) (p₀.comap (algebraMap R ((R ⧸ I) ⧸ P.1))).asIdeal)
    exact h1.symm.trans (h2.trans (h3.trans hr))
  obtain ⟨b⟩ := Module.nonempty_basis_of_flat_of_finrank_eq (R ⧸ I) ((R ⧸ I) ⊗[R] N) r hrk
  exact ⟨(TensorProduct.quotTensorEquivQuotSMul N I).symm.trans (b.equivFun.restrictScalars R)⟩
end GlobalTheory.ShortVal.Halves
