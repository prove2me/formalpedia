-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.FrobeniusSpanLemma.phii_DD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:04:17.813611+00:00
-- url     : https://prove2.me/submissions/c7ef0058-129f-4d5f-8244-24c82da5773a

import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_20.hex_88.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_PhibOLComplete
import Theorems.hex_8c.hex_37.Thm_Formalism_MainNotions_N_Ln34_FrobeniusSpanLemma_phii_EE
import Theorems.hex_b3.hex_b0.Thm_Formalism_MainNotions_N_Ln34_FrobeniusSpanLemma_phii_finite
import Theorems.hex_44.hex_d2.Thm_Formalism_MainNotions_N_Ln34_FrobeniusSpanLemma_phii_basis
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e9.hex_d0.Thm_Formalism_MainNotions_LiftingTheory_phii_EE
import Theorems.hex_e0.hex_b6.Thm_Formalism_MainNotions_LiftingTheory_phii_basis
import Theorems.hex_d0.hex_e7.Thm_Formalism_MainNotions_LiftingTheory_phii_finite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.FrobeniusSpanLemma
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.LiftingTheory
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
namespace Formalism.MainNotions.N.Ln34.FrobeniusSpanLemma
theorem _root_.solution (W : LocWach PD LL O v n) [IsAdicComplete (Ideal.span {((PD.p : ℕ) : O)}) O]
    (T : LocLat G Qp LL O) (hT : IsCrys PD T.ρ) (x : Fin PD.p → W.DD T)
    (h : ∑ k : Fin PD.p, (letπ : LetA O n) ^ (k : ℕ) • W.φD T (x k) = 0) : ∀ k, x k = 0 := by
  rcases subsingleton_or_nontrivial W.EE with hE | hE
  · have := Module.subsingleton W.EE (W.DD T)
    exact fun k => Subsingleton.elim _ _
  have hfin := phii_finite W T hT
  have hfree := (W.DD_free T).1
  let β := Module.finBasis W.EE (W.DD T)
  have hx : ∀ k, W.φD T (x k) = ∑ t, W.φE (β.equivFun (x k) t) • W.φD T (β t) := by
    intro k
    conv_lhs => rw [← β.sum_equivFun (x k), map_sum]
    exact Finset.sum_congr rfl fun t _ => W.φD_smul T _ _
  have h1 : ∑ t, (∑ k : Fin PD.p, (algebraMap (LetA O n) W.EE letπ) ^ (k : ℕ) *
      W.φE (β.equivFun (x k) t)) • W.φD T (β t) = 0 := by
    rw [← h]
    simp_rw [Finset.sum_smul, hx, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun t _ => ?_
    rw [mul_smul, ← map_pow, algebraMap_smul]
  have h2 := phii_basis W T hT β _ h1
  intro k
  apply β.equivFun.injective
  rw [map_zero]
  funext t
  exact phii_EE W (fun k => β.equivFun (x k) t) (congrFun h2 t) k
end Formalism.MainNotions.N.Ln34.FrobeniusSpanLemma
