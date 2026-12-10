-- Prove2me | solution 1 for Formalism.L2.Col.th_carP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T14:18:50.64329+00:00
-- url     : https://prove2.me/submissions/b663c5f6-3c1a-4eb1-a0df-5d36f4a8db6f

import Definitions.hex_ab.hex_ca.Def_Formalism_LocalToGlobal_Columns_LevPackPSameCar
import Definitions.hex_84.hex_21.Def_Formalism_LocalToGlobal_Columns_LastVectorMemSpan
import Definitions.hex_83.hex_aa.Def_Formalism_LocalToGlobal_Columns_TiedXpU
import Definitions.hex_0f.hex_43.Def_Formalism_LocalToGlobal_Columns_CharactersLevelZeroAgree
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_CoordLatticeSelfDualAuxiliary
import Theorems.hex_d7.hex_7b.Thm_Formalism_L2_Col_levelPacking_sameCarrier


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
variable {d : ColDat} (a : ColArgs d) (hS : SpStd d.toColBase) (hH : HostHyp d) (hP : PtSurjP d)
namespace Formalism.L2.Col
theorem _root_.solution (u : d.what₂.Word) :
    Formalism.L2.Forms.SameCar (CF.rankP (d.colRec a)) (Formalism.L2.Herm.crdLat d.sp.X' d.sp.X'.L0) (parabolicClassAgreement a hS hH hP u).lev.Lb
      (levelExponentAtT a hS hH hP u).levP.Uloc (parabolicClassAgreement a hS hH hP u).lev.Uloc
      (levelExponentAtT a hS hH hP u).levP.U (parabolicClassAgreement a hS hH hP u).lev.U
      (fun c => ((levelExponentAtT a hS hH hP u).clsP.y c).1) (fun c => ((parabolicClassAgreement a hS hH hP u).y c).1)
      (fun c t => ((levelExponentAtT a hS hH hP u).clsP.stabI c t).1) (fun c t => ((parabolicClassAgreement a hS hH hP u).stabI c t).1) :=
  levelPacking_sameCarrier d.sp.cm d.hPr d.σ₀ d.levP.inv d.reprP hP _ (hCrdP a hS hH hP u) (crdPr a hS hH)
end Formalism.L2.Col
