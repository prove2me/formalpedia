-- Prove2me | solution 1 for Formalism.L2.Col.tilBaseFv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-11T05:00:30.411428+00:00
-- url     : https://prove2.me/submissions/a4f7ebad-a4ab-40f3-9b7c-98e89bd64f24

import Definitions.hex_83.hex_aa.Def_Formalism_LocalToGlobal_Columns_TiedXpU
import Definitions.hex_97.hex_af.Def_Formalism_LocalToGlobal_Columns_TiedFv
import Definitions.hex_84.hex_ab.Def_Formalism_LocalToGlobal_Columns_TiedXpB
import Theorems.hex_32.hex_73.Thm_Formalism_L2_Col_tb_baseFv
import Theorems.hex_97.hex_38.Thm_Formalism_L2_Col_tb_colDia_top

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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {d : ColDat} (a : ColArgs d) (hS : SpStd d.toColBase) (hH : HostHyp d) (hP : PtSurjP d) (hQ : PtSurj d)
set_option maxHeartbeats 1000000
namespace Formalism.L2.Col
theorem _root_.solution (u : d.what₂.Word) :
    CF.TilBaseFv (tildeLatticeAgreement a hS hH hP u) (classAgreement a hS hH hQ u d.R.m le_rfl) (formModuleEquivAtPlace a hS hH hQ u d.R.m le_rfl) :=
  fun v t x r ht hr =>
    tb_baseFv d.sp.cm d.hX d.hPr d.σ₀ u (d.lev d.R.m) (colDia (X := d.X) (Pr := d.Pr) d.R u d.R.m) (d.repr u d.R.m)
      (hQ u d.R.m) (fun c => (stepGSD (Pr := d.Pr) d.W d.lev u d.R.m).outSec.spec c) (stepCrd a hS hH u d.R.m le_rfl) v
      (tb_colDia_top d.hPr u d.R v) t x r ht hr
end Formalism.L2.Col
