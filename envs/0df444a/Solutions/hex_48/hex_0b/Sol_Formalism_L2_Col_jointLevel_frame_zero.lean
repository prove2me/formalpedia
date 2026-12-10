-- Prove2me | solution 1 for Formalism.L2.Col.jointLevel_frame_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T08:19:15.773181+00:00
-- url     : https://prove2.me/submissions/c1e206fa-d420-4dbb-8922-b35c0a1e479c

import Definitions.hex_0f.hex_43.Def_Formalism_LocalToGlobal_Columns_CharactersLevelZeroAgree
import Definitions.hex_0c.hex_3e.Def_Formalism_LocalToGlobal_Columns_TiedGlRec
import Definitions.hex_89.hex_ba.Def_Formalism_LocalToGlobal_Columns_JointLevelFrameZero
import Theorems.hex_3b.hex_90.Thm_Formalism_L2_Col_glvD_one
import Theorems.hex_17.hex_b6.Thm_Formalism_L2_Col_recGLev_fr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {d : ColDat} (a : ColArgs d) (hS : SpStd d.toColBase) (hH : HostHyp d) (hP : PtSurj d) (hK : LocalLevelIsKOneEverywhere d)
  (S : GSplit (Pr := d.Pr) d.sp.cm) (hI : IwAll d S) (O : AtTOwed a hS hH)
namespace Formalism.L2.Col
theorem _root_.solution (hCh : d.Ch.Ok) (hl : d.lev = colLevS d.Ch) (u : d.what₂.Word) (i : Fin 2) (v : HeightOneSpectrum (𝓞 d.host.F))
    (h : (d.host.g i : 𝓞 d.host.F) ∈ v.asIdeal) :
    (recGLev a S hCh hl hS hH hP u 0 (Nat.zero_le _)).fr i v h =
      Formalism.L2.Forms.reGL (Formalism.L2.Forms.rank_eq_first_level d.R) _ (((hermCols a hS hP hK S hI).lev0 u).frG i v h) := by
  rw [recGLev_fr]
  have h0 : recUnit S u 0 i v h = 1 := by
    unfold recUnit
    rw [if_neg]
    have := d.R.two_le_m
    omega
  show glvD (d.R.N 0) v (recUnit S u 0 i v h) = _
  rw [h0, glvD_one]
  exact (map_one (Formalism.L2.Forms.reGL (Formalism.L2.Forms.rank_eq_first_level d.R) (v.adicCompletion d.host.F))).symm
end Formalism.L2.Col
