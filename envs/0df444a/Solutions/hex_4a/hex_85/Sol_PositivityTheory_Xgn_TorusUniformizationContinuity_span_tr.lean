-- Prove2me | solution 1 for PositivityTheory.Xgn.TorusUniformizationContinuity.span_tr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:44:56.219193+00:00
-- url     : https://prove2.me/submissions/82aa5c02-9757-4253-8576-c12dcff45053

import Mathlib
import Definitions.hex_1b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ToXQFst
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_e1.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieOmegaLatticeVectorBundle
import Definitions.hex_b9.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularFunctionalSpecializes
import Definitions.hex_a5.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsClosureCoords
import Definitions.hex_d4.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackEquivalence
import Definitions.hex_9d.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsCocharacterLieModel
import Definitions.hex_89.hex_13.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TorusUniformizationContinuous
import Theorems.hex_85.hex_87.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_lie_transport_induction
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.TorusUnif
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TorusUniformizationContinuity
open GlobalTheory.CompanionTheory.Ar.LieVB GlobalTheory.CompanionTheory.Ar.RootHt.ArchB GlobalTheory.CompanionTheory.Ar.RootHt.ArchC
namespace PositivityTheory.Xgn.TorusUniformizationContinuity
theorem _root_.solution {X : Scheme.{0}} {G : Over X} [GrpObj G] [Smooth G.hom] {R R' : Type} [CommRing R] [CommRing R']
    {E E' : Type} [AddCommGroup E] [Module R E] [AddCommGroup E'] [Module R' E'] (c : R →+* R') {x : Sp R ⟶ X}
    {y : Sp R' ⟶ X} (h : spMap c ≫ x = y) (M : LieModel G x E) (M' : LieModel G y E') (j : E →ₛₗ[c] E')
    (hj : ∀ e, (M'.pt (j e)).left = spMap (dualMap c) ≫ (M.pt e).left) {n : ℕ} (s : Fin n → E)
    (hs : Submodule.span R (Set.range s) = ⊤) (e' : E') : ∃ a : Fin n → R', ∑ i, a i • j (s i) = e' := by
  rw [← Submodule.mem_span_range_iff_exists_fun]
  refine RootHt.lie_transport_induction c h M M' j hj
    (P := fun e => e ∈ Submodule.span R' (Set.range fun i => j (s i))) (zero_mem _) (fun e => ?_)
    (fun r n hn => Submodule.smul_mem _ r hn) (fun n n' hn hn' => add_mem hn hn') e'
  have he : e ∈ Submodule.span R (Set.range s) := hs ▸ Submodule.mem_top
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 he
  rw [map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [j.map_smulₛₗ]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
end PositivityTheory.Xgn.TorusUniformizationContinuity
