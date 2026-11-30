-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Sl.TorsArch.diffAt_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:49:25.740764+00:00
-- url     : https://prove2.me/submissions/e19dd8a5-0156-4d70-8ab7-46de163ef58f

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_61.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TorsionValueNormEqThetaNorm
import Theorems.hex_d9.hex_89.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsArch_top_le_iff_pt
import Theorems.hex_f6.hex_f1.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsArch_valF_eq
import Theorems.hex_24.hex_0d.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Sl_TorsArch_valAt__eq_dfd8b5072579
import Theorems.hex_fd.hex_64.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsArch_ev_pull
import Theorems.hex_d7.hex_34.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsArch_isOpen_chart
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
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
theorem _root_.solution (V : G.left.Opens) (f : Γ(G.left, V)) {v₀ : Fin g → ℂ} (h : a.pt v₀ c0 ∈ V) :
    DifferentiableAt ℂ (fun v => valF (a.pt v) V f) v₀ := by
  have hh := a.u.hol (a.φ ⁻¹ᵁ V) ((a.φ.app V).hom f)
  have hv : ∀ v, a.pt v c0 ∈ V → ⊤ ≤ (a.u.ex v).left ⁻¹ᵁ a.φ ⁻¹ᵁ V := fun v hv =>
    (top_le_iff_pt (X := a.A.left) (a.u.ex v).left _).2 hv
  have hmem := hh.1.mem_nhds (hv _ h)
  refine (hh.2.differentiableAt hmem).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_chart a V).mem_nhds h] with v hvV
  have t0 : ⊤ ≤ a.pt v ⁻¹ᵁ V := (top_le_iff_pt _ _).2 hvV
  rw [valF_eq _ _ t0, valAt'_eq (X := a.A.left) _ _ (hv v hvV)]
  exact (ev_pull (Y := a.A.left) (a.u.ex v).left a.φ V _ t0 f).symm
end GlobalTheory.CompanionTheory.Ar.Sl.TorsArch
