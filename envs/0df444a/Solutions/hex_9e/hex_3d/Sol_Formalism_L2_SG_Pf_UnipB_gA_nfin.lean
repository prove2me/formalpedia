-- Prove2me | solution 1 for Formalism.L2.SG.Pf.UnipB.gA_nfin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T15:38:11.001003+00:00
-- url     : https://prove2.me/submissions/edcbd373-b4b2-43ae-afe5-6d508557143a

import Mathlib
import Definitions.hex_09.hex_29.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipRat
import Definitions.hex_f7.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipLatPf
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipStmt
import Definitions.hex_6b.hex_d4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipLatStmt
import Definitions.hex_e5.hex_08.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsDifferentialLattice
import Definitions.hex_24.hex_21.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_PrincipalCongruenceMemLevel
import Theorems.hex_f5.hex_a9.Thm_Formalism_L2_SG_Pf_UnipB_nfin_of_pat
import Theorems.hex_c1.hex_80.Thm_Formalism_L2_SG_Pf_UnipB_fmat_gA
import Theorems.hex_46.hex_ad.Thm_Formalism_L2_SG_Pf_Unip_cay_sub_one
import Theorems.hex_15.hex_dd.Thm_Formalism_L2_SG_Pf_Unip_inPat_map
import Theorems.hex_b5.hex_a9.Thm_Formalism_L2_SG_Pf_Unip_inPat_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped Classical TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.UnipB
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.Pf.Unip
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.Pf.UnipB
theorem _root_.solution {k : ℕ} (hk : 1 ≤ k) {Y : Matrix (Kap X) (Kap X) X.B.I.E} (hY : InPat (lvk X) k Y)
    (hYs : Yᴴ * JB X = -(JB X * Y)) : (gA X hk hY hYs).2 ∈ X.NfinU u := by
  refine nfin_of_pat X u _ ((cay (N0 D) Y).map (iE X)) ?_ ?_
  · rw [fmat_gA, gE, BA, BA', Matrix.map_mul, Matrix.map_mul]
  · have h := inPat_map (iE X) (cay_sub_one (N0 D) hY)
    rw [Matrix.map_sub _ (fun a b => map_sub _ a b), Matrix.map_one _ (map_zero _) (map_one _)] at h
    exact inPat_mono hk h
end Formalism.L2.SG.Pf.UnipB
