-- Prove2me | solution 1 for GlobalTheory.ShortVal.Halves.exists_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:15:40.412192+00:00
-- url     : https://prove2.me/submissions/d50f1f75-3c34-4a18-9ffd-920ac78037a7

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_3e.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_ZeroNotAdmissibleOfRankPos
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_b5.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsQuotEquiv
import Definitions.hex_ca.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HalvesFreeAndAdjoint
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
namespace GlobalTheory.ShortVal.Halves
theorem _root_.solution {R Q : Type} [CommRing R] [AddCommGroup Q] [Module R Q] (I : Ideal R) (r : ℕ)
    (e : Q ≃ₗ[R] (Fin r → R ⧸ I)) : ∃ x : Fin r → Q, Submodule.span R (Set.range x) = ⊤ := by
  classical
  have hsur : Function.Surjective (algebraMap R (R ⧸ I)) := Ideal.Quotient.mk_surjective
  refine ⟨fun b => e.symm (Pi.single b 1), ?_⟩
  have hfun : (fun b : Fin r => (Pi.single b (1 : R ⧸ I) : Fin r → R ⧸ I)) =
      ⇑(Pi.basisFun (R ⧸ I) (Fin r)) := funext fun b => (Pi.basisFun_apply _ _ b).symm
  have h1 : Submodule.span R (Set.range fun b : Fin r => (Pi.single b (1 : R ⧸ I) : Fin r → R ⧸ I)) = ⊤ := by
    rw [← Submodule.restrictScalars_span R (R ⧸ I) hsur, Submodule.restrictScalars_eq_top_iff, hfun]
    exact (Pi.basisFun (R ⧸ I) (Fin r)).span_eq
  have h2 : (Set.range fun b => e.symm (Pi.single b 1)) =
      (e.symm : (Fin r → R ⧸ I) →ₗ[R] Q) '' Set.range fun b : Fin r => (Pi.single b (1 : R ⧸ I) : Fin r → R ⧸ I) := by
    rw [← Set.range_comp]; rfl
  rw [h2, Submodule.span_image, h1, Submodule.map_top, LinearEquiv.range]
end GlobalTheory.ShortVal.Halves
