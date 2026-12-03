-- Prove2me | solution 1 for Formalism.L2.Col.heckeFam_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T07:46:12.966704+00:00
-- url     : https://prove2.me/submissions/94c072d4-0d1a-40fc-a193-855edd58c263

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Theorems.hex_b0.hex_d2.Thm_Formalism_L2_Col_heckeD_op_apply
import Theorems.hex_d2.hex_da.Thm_Formalism_L2_Col_DecoSet_heckeSet_zero
import Theorems.hex_58.hex_71.Thm_Formalism_L2_Col_DecoPts_mem_nb_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Module Module.End Formalism.L2.NCov
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))} {S : GSD K}
namespace Formalism.L2.Col
theorem _root_.solution (c : DecoPts S E n ST SG) (S0 : Set (HeightOneSpectrum (𝓞 E))) (P : LevOff ST SG S0) :
    heckeFam c S0 (P, 0) = 1 := by
  refine LinearMap.ext fun φ => Subtype.ext (funext fun d => ?_)
  have h : c.nb P.1.asIdeal 0 d = {d} := by
    ext e
    rw [c.mem_nb_iff, DecoSet.heckeSet_zero, Set.mem_singleton_iff, Finset.mem_singleton,
      c.pts.apply_eq_iff_eq]
  change (((heckeD c P.1.asIdeal 0).op φ : S.EqFun) : S.D → S.V) d = _
  rw [heckeD_op_apply, h, Finset.sum_singleton]
  rfl
end Formalism.L2.Col
