-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Sl.TorsArch.R_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:05:23.284652+00:00
-- url     : https://prove2.me/submissions/795bb93b-dd1f-4e91-9460-99508db71156

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_61.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TorsionValueNormEqThetaNorm
import Theorems.hex_70.hex_b6.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsArch_valF_unit_ne
import Theorems.hex_69.hex_5c.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsArch_valF_g_linComb
import Theorems.hex_28.hex_7b.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsArch_valF_gen
import Theorems.hex_6e.hex_d1.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsArch_pt_nsmul
import Theorems.hex_e7.hex_e6.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsArch_fi_ne
import Theorems.hex_0c.hex_1f.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsArch_fi_compat
import Theorems.hex_5e.hex_fb.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsArch_alg_indep
import Theorems.hex_06.hex_71.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsArch_mem_wc
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.TorsArch
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] {P : RigLB G} {z : Sp ℂ ⟶ S} {g : ℕ}
  (a : ArchFrame P z g)
variable {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Sl.TorsArch
theorem _root_.solution (t : GenN P N) (ht : t.IsGen) {i j i' j' : P.L.ι} {v : Fin g → ℂ}
    (hi : a.pt (N • v) c0 ∈ P.L.U i) (hj : a.pt v c0 ∈ P.L.U j)
    (hi' : a.pt (N • v) c0 ∈ P.L.U i') (hj' : a.pt v c0 ∈ P.L.U j') : R a t i j v = R a t i' j' v := by
  have hc := mem_wc a hi hj
  have hc' := mem_wc a hi' hj'
  have e2 : valF (a.pt v) (LB.wchart P.L ![((𝟙 G : G ⟶ G) ^ N).left, 𝟙 G.left] ![i, j] ⊓
        LB.wchart P.L ![((𝟙 G : G ⟶ G) ^ N).left, 𝟙 G.left] ![i', j'])
        ((LB.LinComb P.L (K := Fin 2) ![((𝟙 G : G ⟶ G) ^ N).left, 𝟙 G.left]
          ![1, -((N : ℤ) ^ 2)]).g ![i, j] ![i', j']).val =
      valF (a.pt (N • v)) (P.L.U i ⊓ P.L.U i') (P.L.g i i').val *
        (valF (a.pt v) (P.L.U j ⊓ P.L.U j') (P.L.g j j').val ^ (N ^ 2))⁻¹ := by
    refine (valF_g_linComb P.L _ _ (a.pt v) ![i, j] ![i', j'] hc hc').trans ?_
    rw [Fin.prod_univ_two, pt_nsmul]
    change valF (a.pt v ≫ ((𝟙 G : G ⟶ G) ^ N).left) (P.L.U i ⊓ P.L.U i') (P.L.g i i').val ^ (1 : ℤ) *
      valF (a.pt v ≫ 𝟙 G.left) (P.L.U j ⊓ P.L.U j') (P.L.g j j').val ^ (-((N : ℤ) ^ 2)) = _
    rw [zpow_one, Category.comp_id, zpow_neg]
    congr 2
  have e1 := (valF_gen t ht (a.pt v) ![i, j] ![i', j'] hc hc').trans (congrArg (· * _) e2)
  exact alg_indep (valF_unit_ne (a.pt (N • v)) (P.L.g i i') ⟨hi, hi'⟩)
    (valF_unit_ne (a.pt v) (P.L.g j j') ⟨hj, hj'⟩) (fi_ne a hi') e1
    (fi_compat a hi hi') (fi_compat a hj hj')
end GlobalTheory.CompanionTheory.Ar.Sl.TorsArch
