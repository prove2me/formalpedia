-- Prove2me | solution 1 for Formalism.L2.Col.characters_level_zero_agree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T11:48:05.918735+00:00
-- url     : https://prove2.me/submissions/5fb2431d-8b95-4205-aeef-d3d6310b94b0

import Definitions.hex_4b.hex_bb.Def_Formalism_LocalToGlobal_Columns_HermOwed
import Definitions.hex_0f.hex_43.Def_Formalism_LocalToGlobal_Columns_CharactersLevelZeroAgree
import Theorems.hex_ee.hex_bd.Thm_Formalism_L2_Col_levPack_sameCar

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
  (S : GSplit (Pr := d.Pr) d.sp.cm) (hI : IwAll d S)
namespace Formalism.L2.Col
theorem _root_.solution (u : d.what₂.Word) :
    Formalism.L2.Forms.SameCar (Formalism.L2.Forms.rank_eq_first_level d.R) ((hermCols a hS hP hK S hI).lev0 u).Lb (classAgreement a hS hH hP u 0 (Nat.zero_le _)).lev.Lb
      ((hermCols a hS hP hK S hI).lev0 u).Uloc (classAgreement a hS hH hP u 0 (Nat.zero_le _)).lev.Uloc
      ((hermCols a hS hP hK S hI).lev0 u).U (classAgreement a hS hH hP u 0 (Nat.zero_le _)).lev.U
      (fun c => (((hermCols a hS hP hK S hI).lev0 u).y c).1) (fun c => ((classAgreement a hS hH hP u 0 (Nat.zero_le _)).y c).1)
      (fun c t => (((hermCols a hS hP hK S hI).lev0 u).stabI c t).1)
      (fun c t => ((classAgreement a hS hH hP u 0 (Nat.zero_le _)).stabI c t).1) :=
  levPack_sameCar d.sp.cm d.hX d.hPr d.σ₀ u (d.lev 0) _ _ _ _ (hK u 0) (hCrd0 hS u) (stepCrd a hS hH u 0 (Nat.zero_le _))
end Formalism.L2.Col
