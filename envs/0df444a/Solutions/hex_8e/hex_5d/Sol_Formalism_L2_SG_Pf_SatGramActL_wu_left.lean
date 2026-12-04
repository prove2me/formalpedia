-- Prove2me | solution 1 for Formalism.L2.SG.Pf.SatGramActL.wu_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:51:39.783269+00:00
-- url     : https://prove2.me/submissions/c12752c6-50f2-427b-8651-2fb6421074ef

import Mathlib
import Definitions.hex_50.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActLStmt
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_8e.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActL
import Theorems.hex_f1.hex_e9.Thm_P2M_Formalism_L2_SG_Pf_SatGramActL_psiInfU_one__550e8b83c07f
import Theorems.hex_70.hex_e3.Thm_Formalism_L2_SG_PoincareInHH_Cut_psiInf_mul_H
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.NormCut Formalism.L2.SG.PoincareInHH.PoincareSetting
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.SatGramActL
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.SatGramActL
theorem _root_.solution (w : D.what₂.Word) {s : X.B.I.Ginf} (hs : s ∈ Hinf X w) (x : X.B.I.Ginf) :
    X.Wu w (s * x) = X.piU w s (X.Wu w x) := by
  have h1 : X.Wu w (s * x) = X.psiInfU w s • X.piU w s (X.Wu w x) :=
    (X.Wu_spec w).1 s (hinf_le_sinf X w s hs) x
  have hp : X.psiInfU w s = 1 := by
    have := Formalism.L2.SG.PoincareInHH.Cut.psiInf_mul_H X w 1 s hs
    rw [one_mul] at this
    rw [this, psiInfU_one']
  rw [h1, hp, one_smul]
end Formalism.L2.SG.Pf.SatGramActL
