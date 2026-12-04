-- Prove2me | solution 1 for GlobalTheory.GeoLevel.exists_isLift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T04:35:47.634264+00:00
-- url     : https://prove2.me/submissions/cc245bc5-0080-487f-9dec-d37db54bb2f9

import Mathlib
import Definitions.hex_39.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPinnedOfIsUnf
import Definitions.hex_04.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCharacterEmbeddingCompat
import Definitions.hex_1a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteGroupLiftsToParahoricLevelStatement
import Definitions.hex_68.hex_46.Def_Formalism_LocalToGlobal_HermitianColumns_CoordinateLatticeSelfDual
import Definitions.hex_ab.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelGroupLiftExists
import Theorems.hex_3e.hex_0f.Thm_GlobalTheory_GeoLevel_isBaseFrame_of_isLatBasis
import Theorems.hex_e2.hex_0c.Thm_GlobalTheory_GeoLevel_not_isConjPl_of_le
import Theorems.hex_c1.hex_f2.Thm_GlobalTheory_GeoLevel_finR_rfl
import Theorems.hex_05.hex_95.Thm_Formalism_L2_DIV_upper_block_val_submatrix
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_dd.hex_60.Thm_GlobalTheory_T_finite_group_lifts_to_parahoric_level


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Lev GlobalTheory.IndefiniteRowSideFullHecke.LatticeBasisLifts GlobalTheory.GeoLevel
open GlobalTheory.Member (FinCong IotaOK)
open GlobalTheory.LevelCusp (IsMatch)
open GlobalTheory.Dict (castFr)
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GeoLevel
namespace GlobalTheory.GeoLevel
theorem _root_.solution : ∀ (D : D7) (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E) (l : Level H) (V : HSp D) (r : ℕ) (hr : V.rank = r) (β : GL (Fin r) (EAf D)) (Pg : Finset (Formalism.L2.DIV.Pl D.host.E)), IsLatBasis V hr β → (∀ w, w ∈ Pg ↔ l.Mb ≤ w.asIdeal) → ∀ g : Formalism.L2.DIV.G0 Pg r, ∃ κ, IsLift V hr β Pg g κ := by
  intro D H l V r hr β Pg hβ hPg g
  subst hr
  obtain ⟨κ, h1, h2, h3⟩ := GlobalTheory.T.finite_group_lifts_to_parahoric_level V β (datW V.rank Pg (Formalism.L2.DIV.LevelP.triv Pg V.rank ℂ) Frm.B)
    (GlobalTheory.Member.latC V) 1 (isBaseFrame_of_isLatBasis V β hβ) rfl
    (fun w hw w' hw' => not_isConjPl_of_le l ((hPg w).1 hw) ((hPg w').1 hw')) g
  have hs : finR V rfl κ ∈ Formalism.L2.DIV.St β := by
    rw [finR_rfl]; exact Formalism.L2.DIV.parLev_St h2
  refine ⟨κ, h1, hs, fun w => ?_⟩
  have h4 : Formalism.L2.DIV.upperLeftBlock le_rfl (Formalism.L2.DIV.redFn β w.1 (finE V κ)) = g w := congrFun h3 w
  have h5 := Formalism.L2.DIV.upper_block_val_submatrix (r := V.rank) le_rfl
    (Formalism.L2.DIV.blockTri_blkOf_le _ _ (Formalism.L2.DIV.parLev_g h2 w.2))
  rw [h4, ← finR_rfl, Formalism.L2.DIV.redFn, Formalism.L2.DIV.extendOne_of_mem _ hs] at h5
  apply Units.ext
  rw [h5]
  rfl
end GlobalTheory.GeoLevel
