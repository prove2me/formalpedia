-- Prove2me | solution 1 for Formalism.L2.Ker.AmbIn.xiHyp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:04:50.823993+00:00
-- url     : https://prove2.me/submissions/da077855-3976-40c7-8fd0-c30c88c15a0a

import Mathlib
import Definitions.hex_83.hex_4d.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData
import Definitions.hex_2b.hex_b7.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_BaseLinkOfNonzeroDelta
import Definitions.hex_51.hex_53.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_BaseExP
import Definitions.hex_7a.hex_82.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_Smooth
import Definitions.hex_96.hex_22.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_AmbOfENeSd
import Definitions.hex_78.hex_94.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_Imports
import Definitions.hex_87.hex_b2.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_SplitPairOfGen
import Definitions.hex_f5.hex_74.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_DiagramFitsSourceRank
import Definitions.hex_42.hex_79.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_XiEquivD
import Definitions.hex_d8.hex_75.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_XiEquivCOf
import Definitions.hex_7d.hex_c8.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColDatK
import Theorems.hex_95.hex_eb.Thm_Formalism_L2_Ker_repN_sd
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_ea.hex_a7.Thm_Formalism_L2_Host_HostTied_embE
import Theorems.hex_16.hex_b2.Thm_Formalism_L2_Ker_AmbIn_chiF_ne
import Theorems.hex_c5.hex_38.Thm_Formalism_L2_Ker_AmbIn_eSmooth
import Theorems.hex_0d.hex_08.Thm_Formalism_L2_Ker_qe_one
import Theorems.hex_3c.hex_1d.Thm_Formalism_L2_Ker_xiHypD
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.MainNotions Formalism.L2.Col Formalism.L2.GlobalTheoryTheory.Jets
variable (d : ColDat)
variable {d}
set_option maxHeartbeats 1600000
namespace Formalism.L2.Ker
namespace AmbIn
theorem _root_.solution (I : AmbIn d) (h : d.what₂.embLL.comp d.embE = d.host.φ₀) (hχ : Cd.TaylorLogMetric.IsChi (carD d) I.χ) (S : Set ℕ)
    (m0 : Fin d.R.m → Formalism.L2.Host.HChar d.X.E) {n m2 : ℕ} (hm : d.R.m = m2 + 2) (G : ChainGlob (Pr := d.Pr) d.W d.σ₀)
    (rat : ∀ u i, i < d.R.m → I.amb.JetsRat (d.R.N i) (d.R.N (i + 1)) (Sall (selD d) (Formalism.L2.DIV.mu0 d.X.F d.X.E d.X.K S) u)
      (cAof (selD d) _ (cstD d S m0 n) * cBof (selD d) _ (cstD d S m0 n) u))
    (rho : ∀ u, RhoScal (Pr := d.Pr) d.W d.lev d.Ch (selD d) (Formalism.L2.DIV.mu0 d.X.F d.X.E d.X.K S) (cstD d S m0 n) G I.amb u) (u : d.Pr.Word) :
    XiHyp (Pr := d.Pr) d.W d.lev d.Ch (selD d) (Formalism.L2.DIV.mu0 d.X.F d.X.E d.X.K S) (cstD d S m0 n) I.amb u
      (refXi1 d.Ch (selD d) (Formalism.L2.DIV.mu0 d.X.F d.X.E d.X.K S) (cstD d S m0 n) (idxD d S m2) (qe_one (selD d)) m2 (alD d S m2) u) G :=
  xiHypD d S m0 hm G I.amb rfl (fun i _ => I.eSmooth h i (i + 1)) rat
    (fun u i _ c c' => I.chiF_ne h hχ i (i + 1) (repN_sd u i c) (repN_sd u (i + 1) c')) rho u
end AmbIn
end Formalism.L2.Ker
