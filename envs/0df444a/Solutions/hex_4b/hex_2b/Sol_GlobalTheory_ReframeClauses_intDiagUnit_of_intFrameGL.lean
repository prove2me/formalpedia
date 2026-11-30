-- Prove2me | solution 1 for GlobalTheory.ReframeClauses.intDiagUnit_of_intFrameGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:51:00.180193+00:00
-- url     : https://prove2.me/submissions/ea63d02e-a363-43fd-9a1f-369fd0f0105d

import Mathlib
import Definitions.hex_9d.hex_24.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAllProofFree
import Definitions.hex_88.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntFrames
import Definitions.hex_d7.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_WtFieldPfA
import Definitions.hex_fd.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_GeneralizedScalarsNumberField
import Definitions.hex_f1.hex_33.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ReFrameIffReframeIntegral
import Theorems.hex_6f.hex_b4.Thm_GlobalTheory_ReframeClauses_sClause_iff
import Theorems.hex_1a.hex_fb.Thm_GlobalTheory_ReframeClauses_valV_unit
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_34.hex_bf.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GeneralizedScalarsNumberField_genScal_existsUnique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.ReframeClauses
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open IsDedekindDomain
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.GeneralizedScalarsNumberField
open Formalism.L2.PjFree (FrBaseChg ReFrame XoNumPt TanLin SClause IntRebase)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l}
variable (Xo c)
variable {Xo c}
namespace GlobalTheory.ReframeClauses
theorem _root_.solution (h : IntFrameGL Xo c) : IntDiagUnit Xo c := by
  intro T io y y' t
  let _ := io.toAlgebra
  rintro ⟨hx, hu, hs⟩ o
  rcases o with _ | ⟨τ, i⟩
  · obtain ⟨a, ha⟩ := h.2 T io y.1 y'.1 y.2.2 y'.2.2 hx
    rw [(genScal_existsUnique y.1 y'.1 hx).unique ((sClause_iff _ _ _).1 hs) ha]
    exact valV_unit a.isUnit
  · obtain ⟨M, hM⟩ := h.1 T io y.1 y'.1 y.2.2 y'.2.2 hx τ
    choose cf h1 h2 h3 using hu τ
    have e : ∀ i j, cf i j = algebraMap T.V T.Fr (M.1 i j) := fun i =>
      congrFun ((y.1.basis τ _ (hx ▸ y'.1.tan τ i) (y'.1.eig τ i)).unique (h3 i) (hM i))
    have hT : M.1.BlockTriangular OrderDual.toDual := fun i j hij =>
      IsFractionRing.injective T.V T.Fr (by rw [← e, h2 i j hij, map_zero])
    have hd : IsUnit (∏ i, M.1 i i) := by
      rw [← Matrix.det_of_lowerTriangular _ hT]
      exact (Matrix.isUnit_iff_isUnit_det _).1 M.isUnit
    rw [← h1, e]
    exact valV_unit (isUnit_of_dvd_unit (Finset.dvd_prod_of_mem (fun i => M.1 i i) (Finset.mem_univ i)) hd)
end GlobalTheory.ReframeClauses
