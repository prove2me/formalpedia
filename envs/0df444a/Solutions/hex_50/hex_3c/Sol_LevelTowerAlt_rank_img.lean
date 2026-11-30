-- Prove2me | solution 1 for LevelTowerAlt.rank_img
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:06:28.227037+00:00
-- url     : https://prove2.me/submissions/03f22dad-e718-4d96-ba7b-be29287024af

import Definitions.hex_d2.hex_c5.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsSmulMemEig
import Definitions.hex_6c.hex_92.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogIndexOfOrthogonalFamily
import Definitions.hex_13.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeIdeal
import Definitions.hex_d9.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_PLocalChange
import Definitions.hex_0c.hex_4e.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_LinearIndependentImg
import Theorems.hex_f5.hex_a4.Thm_P2M_GroundTheory_Heights__Heights_HermitianBundle_degree_eq_arithDegree_1ab30fd3c0e4
import Theorems.hex_5e.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_LatticeLemmas_finrank_submodule_eq_1be2d015868a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LevelTowerAlt
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights
variable {E L Ψ V : Type} [Field E] [NumberField E] [Field L] [NumberField L] [AddCommGroup V] [Module L V]
  [Module (𝓞 L) V] [IsScalarTower (𝓞 L) L V] (A : LinPt E L Ψ V)
variable {s : Ψ ⊕ Ψ} {r k : ℕ} {w : Fin r → V} {q : Fin k → A.Λ}
namespace LevelTowerAlt
theorem _root_.solution (hli : LinearIndependent (𝓞 L) fun c => A.f (q c)) (hq : ∀ c, (q c : V) ∈ A.eig s)
    (hi : (Submodule.span (𝓞 L) (Set.range fun c => A.f (q c))).toAddSubgroup.relIndex (A.img s).toAddSubgroup ≠ 0) :
    A.Bq.rank (A.img s) = k ∧ A.Bq.degree (A.img s) =
      Real.log ((Submodule.span (𝓞 L) (Set.range fun c => A.f (q c))).toAddSubgroup.relIndex
        (A.img s).toAddSubgroup : ℕ) - (∑ ι : L →+* ℂ, Real.log (A.gramDet ι q)) / 2 := by
  let y : Fin k → A.img s := fun c => ⟨A.f (q c), q c, hq c, rfl⟩
  have hy : LinearIndependent (𝓞 L) y := LinearIndependent.of_comp (A.img s).subtype hli
  have hsp : (Submodule.span (𝓞 L) (Set.range fun c => A.f (q c))).comap (A.img s).subtype =
      Submodule.span (𝓞 L) (Set.range y) := by
    rw [← Submodule.comap_map_eq_of_injective (A.img s).injective_subtype (Submodule.span (𝓞 L) (Set.range y)),
      Submodule.map_span, ← Set.range_comp]
    rfl
  have hidx : (Submodule.span (𝓞 L) (Set.range fun c => A.f (q c))).toAddSubgroup.relIndex (A.img s).toAddSubgroup =
      (Submodule.span (𝓞 L) (Set.range y)).toAddSubgroup.index := by
    rw [← hsp]
    rfl
  rw [hidx] at hi ⊢
  have hr : Module.finrank (𝓞 L) (A.img s) = k := by
    rw [← LatticeLemmas.finrank_submodule_eq (Submodule.span (𝓞 L) (Set.range y)) fun x => ?_,
      finrank_span_eq_card hy, Fintype.card_fin]
    refine ⟨((Submodule.span (𝓞 L) (Set.range y)).toAddSubgroup.index : 𝓞 L), Nat.cast_ne_zero.2 hi, ?_⟩
    rw [Nat.cast_smul_eq_nsmul]
    exact AddSubgroup.nsmul_index_mem (Submodule.span (𝓞 L) (Set.range y)).toAddSubgroup x
  refine ⟨hr, ?_⟩
  rw [HermitianBundle.degree_eq_arithDegree, arithDegree_eq _ hy (by rw [Fintype.card_fin, hr]), degreeWith,
    one_div_mul_eq_div]
  rfl
end LevelTowerAlt
