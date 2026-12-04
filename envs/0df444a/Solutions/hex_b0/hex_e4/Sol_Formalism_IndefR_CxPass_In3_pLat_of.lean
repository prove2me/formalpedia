-- Prove2me | solution 1 for Formalism.IndefR.CxPass.In3.pLat_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T19:06:58.158954+00:00
-- url     : https://prove2.me/submissions/7d0ae354-2117-46a9-bcb5-ba36c8ef52a0

import Mathlib
import Definitions.hex_9f.hex_79.Def_Formalism_LocalToGlobal_IndefiniteReal_InBlock
import Definitions.hex_1f.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSand
import Definitions.hex_ec.hex_34.Def_Formalism_LocalToGlobal_IndefiniteReal_RowGSurj
import Theorems.hex_4c.hex_93.Thm_Formalism_IndefR_CxPass_In3_rowG_surj
import Theorems.hex_2c.hex_e1.Thm_Formalism_IndefR_CxPass_In_rowG_surj
import Theorems.hex_76.hex_bf.Thm_Formalism_IndefR_CxPass_Sand_glue_lattice
import Theorems.hex_af.hex_03.Thm_Formalism_L2_DIV_BlockDat_Lam_lat
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_48.hex_b6.Thm_P2M_Formalism_DivisionValues_GluingInclusion_matLat_lattice__63e4ff29817d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.L2.GlobalTheoryTheory.DivPassage
open Formalism.IndefR.CxPass.In3
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}
  (I : In3 K G Pl0 I0 Ty T m)
namespace Formalism.IndefR.CxPass.In3
theorem _root_.solution (_hJt : I.PJt) : I.PLat := by
  intro s hH
  have : Finite T := hH.ok.ok2.tup_fin
  exact Sand.glue_lattice I.A3.fam3.base3.μ0 I.X.μ
    (fun t => matLat (I.X.rowMat I.cg false t) ((lv (faceOf3 I.A3 ⊥ 1 I.P1 I.ψ1 I.Dc I.Sp I.Zsc I.X.zs) false).abelian₂ t))
    (fun t => GluingInclusion.matLat_lattice' _ (rowG_surj hH t) _
      (show Submodule.IsLattice K ((I.A.fam.R t).abelian₂ (Lvl.full I.A.fam.X) (I.X.Z t)) from
        BlockDat.Lam_lat hH.ok.ok2.conj (hH.ok.ok2.what₂ t) hH.ok.ok2.irr))
end Formalism.IndefR.CxPass.In3
