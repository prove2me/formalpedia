-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Sl.TorsArch.valF_g_linComb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:36:09.929238+00:00
-- url     : https://prove2.me/submissions/e7065507-cd8e-45f8-a0f9-09ace8eb7e57

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_61.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TorsionValueNormEqThetaNorm
import Theorems.hex_d9.hex_89.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsArch_top_le_iff_pt
import Theorems.hex_f6.hex_f1.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsArch_valF_eq
import Theorems.hex_60.hex_ae.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsArch_ev_res
import Theorems.hex_fd.hex_64.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsArch_ev_pull
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_17.hex_65.Thm_GroundTheory_Arith_SchemeCoh_ev_res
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
variable {X Y : Scheme.{0}}
namespace GlobalTheory.CompanionTheory.Ar.Sl.TorsArch
theorem _root_.solution (L : LB X) {K : Type} [Fintype K] (φ : K → (Y ⟶ X)) (ε : K → ℤ) (x : Sp ℂ ⟶ Y)
    (j j' : K → L.ι) (h : x c0 ∈ LB.wchart L φ j) (h' : x c0 ∈ LB.wchart L φ j') :
    valF x (LB.wchart L φ j ⊓ LB.wchart L φ j') ((LB.LinComb L φ ε).g j j').val =
      ∏ k, valF (x ≫ φ k) (L.U (j k) ⊓ L.U (j' k)) (L.g (j k) (j' k)).val ^ ε k := by
  have h0 : ⊤ ≤ x ⁻¹ᵁ (LB.wchart L φ j ⊓ LB.wchart L φ j') := (top_le_iff_pt x _).2 ⟨h, h'⟩
  refine (valF_eq x _ h0 _).trans ?_
  show (Units.map (ev x _ h0).toMonoidHom (∏ k, _)).val = _
  rw [map_prod, Units.coe_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [map_zpow, Units.val_zpow_eq_zpow_val]
  congr 1
  have hk : (x ≫ φ k) c0 ∈ L.U (j k) ⊓ L.U (j' k) :=
    ⟨Set.mem_iInter.1 h k, Set.mem_iInter.1 h' k⟩
  have hk' : ⊤ ≤ (x ≫ φ k) ⁻¹ᵁ (L.U (j k) ⊓ L.U (j' k)) := (top_le_iff_pt _ _).2 hk
  rw [valF_eq _ _ hk']
  have hk2 : ⊤ ≤ x ⁻¹ᵁ φ k ⁻¹ᵁ (L.U (j k) ⊓ L.U (j' k)) := (top_le_iff_pt x _).2 hk
  exact (ev_res x _ h0 hk2 _).trans (ev_pull x (φ k) _ hk2 hk' _)
end GlobalTheory.CompanionTheory.Ar.Sl.TorsArch
