-- Prove2me | solution 1 for Formalism.L2.SG.Pf.PCount.zzplusOf_mul_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:53:49.960651+00:00
-- url     : https://prove2.me/submissions/8de9a46c-aae7-4c4b-b157-5e8ab5b9609b

import Definitions.hex_38.hex_5a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCountP
import Definitions.hex_3c.hex_69.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PcIntGen
import Definitions.hex_79.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ZzPlusSecondProjection
import Theorems.hex_f4.hex_aa.Thm_Formalism_L2_SG_Pf_PCount_zzPlus_first_projection
import Theorems.hex_10.hex_7c.Thm_Formalism_L2_SG_Pf_PCount_zzPlus_second_projection
import Theorems.hex_5c.hex_6e.Thm_Formalism_L2_SG_Pf_AtPt_glue_map_fst
import Theorems.hex_0b.hex_c2.Thm_Formalism_L2_SG_Pf_AtPt_glue_map_snd
import Theorems.hex_32.hex_a9.Thm_Formalism_L2_SG_Pf_AtPt_isLo_transpose
import Theorems.hex_b7.hex_28.Thm_Formalism_L2_SG_Pf_AtPt_isUp_map
import Theorems.hex_4d.hex_97.Thm_Formalism_L2_SG_Pf_AtPt_lo_corner_up
import Theorems.hex_16.hex_df.Thm_Formalism_L2_SG_Pf_AtPt_mat_eq
import Theorems.hex_11.hex_06.Thm_Formalism_MainNotions_LocalModelPeriodLattices_mat_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.PCount
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB
open Classical ValuativeRel
open Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.TermLoc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [CommRing E] [Algebra F E]
  [TopologicalSpace E] [MeasurableSpace E] {M : Loc.Model F E} {r : ℕ}
namespace Formalism.L2.SG.Pf.PCount
theorem _root_.solution {g : Loc.SplitG M.L} (hM : M.split = some g) (Zh V : Matrix (Fin (r + 1)) (Fin (r + 1)) E)
    (T T' : F) (hV : IsUp V) :
    Loc.HermSp.ZZplusOf M (Zh * V) T T' =
      glue g.e 1 (V.map (p2 g.e)).transpose * Loc.HermSp.ZZplusOf M Zh T T' * glue g.e (V.map (p1 g.e)) 1 := by
  have hV1 : IsUp (V.map (p1 g.e)) := isUp_map (p1 g.e) hV
  have hV2 : IsLo (V.map (p2 g.e)).transpose := isLo_transpose (isUp_map (p2 g.e) hV)
  have h1L : IsLo (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) F) :=
    ⟨fun a => Matrix.one_apply_eq a, fun a b h => Matrix.one_apply_ne (ne_of_lt h)⟩
  have h1U : IsUp (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) F) :=
    ⟨fun a => Matrix.one_apply_eq a, fun a b h => Matrix.one_apply_ne (ne_of_gt h)⟩
  have c1 : (Ecorner r : Matrix (Fin (r + 1)) (Fin (r + 1)) F) * V.map (p1 g.e) = Ecorner r := by
    have := lo_corner_up h1L hV1; rwa [Matrix.one_mul] at this
  have c2 : (V.map (p2 g.e)).transpose * (Ecorner r : Matrix (Fin (r + 1)) (Fin (r + 1)) F) = Ecorner r := by
    have := lo_corner_up hV2 h1U; rwa [Matrix.mul_one] at this
  apply mat_eq g.e
  · rw [Matrix.map_mul, Matrix.map_mul, glue_map_fst, glue_map_fst, zzPlus_first_projection hM, zzPlus_first_projection hM, Matrix.one_mul, Matrix.map_mul,
      Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, c1]
  · rw [Matrix.map_mul, Matrix.map_mul, glue_map_snd, glue_map_snd, zzPlus_second_projection hM, zzPlus_second_projection hM, Matrix.mul_one, Matrix.map_mul,
      Matrix.transpose_mul, Matrix.mul_sub, Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_smul, c2]
end Formalism.L2.SG.Pf.PCount
