-- Prove2me | solution 1 for GlobalTheory.HilbAff.Locus.basic_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T07:02:50.889151+00:00
-- url     : https://prove2.me/submissions/81b8f0bc-46db-4ce5-a6aa-9c8a9ddf726b

import Mathlib
import Definitions.hex_ae.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapBcComp
import Definitions.hex_2e.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullbackPbMap
import Definitions.hex_7b.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_BaseChangeKernels_Affine
import Definitions.hex_6a.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeModuleComplementSupportCompact
import Definitions.hex_0d.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveLinearCombinationOfRankAtStalkStatement
import Definitions.hex_73.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSupportQuotientSpanIffOfIsPushoutStatement
import Definitions.hex_81.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionsFiniteFlatRankOfFiniteFlatStatement
import Definitions.hex_7c.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenAffineHilbertChartBasicLocus
import Theorems.hex_8b.hex_e7.Thm_GlobalTheory_HilbAff_Locus_secs_props
import Theorems.hex_48.hex_ef.Thm_GlobalTheory_T_linearCombination_bijective_of_rankAtStalk_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open GlobalTheory GlobalTheory.HilbAff GlobalTheory.HilbAff.Locus
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {r N : ℕ}
namespace GlobalTheory.HilbAff.Locus
theorem _root_.solution (e : Module.Basis (Fin N) A B) (σ : Fin r ↪ Fin N) {T : Scheme.{0}}
    (y : (functor A B r).obj (op T)) :
    Basic A B e σ y ↔ ∀ U : T.affineOpens, bad e σ y U = ∅ := by
  refine forall_congr' fun U => ?_
  letI := ((proj y).app U).hom.toAlgebra
  obtain ⟨h1, h2, h3⟩ := secs_props y U U.2
  have hf : (fun c : Fin r → Γ(T, U) => ∑ k, ((proj y).app U).hom (c k) * gens e σ y U k) =
      Fintype.linearCombination Γ(T, U) (gens e σ y U) := by
    ext c
    simp [Fintype.linearCombination_apply, Algebra.smul_def]
    rfl
  change Function.Bijective (fun c : Fin r → Γ(T, U) =>
    ∑ k, ((proj y).app U).hom (c k) * gens e σ y U k) ↔ _
  rw [hf]
  refine ⟨fun hb => ?_, fun hb => GlobalTheory.T.linearCombination_bijective_of_rankAtStalk_eq _ _ r h3 _ hb⟩
  show Module.support _ _ = ∅
  rw [Module.support_eq_empty_iff, Submodule.Quotient.subsingleton_iff,
    ← Fintype.range_linearCombination, LinearMap.range_eq_top]
  exact hb.2
end GlobalTheory.HilbAff.Locus
