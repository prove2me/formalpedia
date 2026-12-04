-- Prove2me | solution 1 for Formalism.L2.SG.Pf.SatGramActL.incl_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:05:30.849884+00:00
-- url     : https://prove2.me/submissions/c4874412-8498-4f60-bf1e-87585397287b

import Mathlib
import Definitions.hex_50.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActLStmt
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_8e.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActL
import Theorems.hex_c7.hex_d5.Thm_Formalism_L2_SG_Pf_Level_af_ntriv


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
open Matrix
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.SatGramActL
theorem _root_.solution {a b : Fin X.B.I.n → X.B.I.E} (h : incl X.B.I a = incl X.B.I b) : a = b := by
  haveI := Formalism.L2.SG.Pf.Level.af_ntriv X.B.I.F
  have hinj : Function.Injective (Formalism.UG.inclE (F := X.B.I.F) (E := X.B.I.E) (Af X.B.I.F)) := by
    first
      | exact Algebra.TensorProduct.includeLeft_injective (S := X.B.I.F) (RingHom.injective _)
      | exact Algebra.TensorProduct.includeLeft_injective (R := X.B.I.F) (RingHom.injective _)
      | exact Algebra.TensorProduct.includeLeft_injective (RingHom.injective _)
  funext i
  exact hinj (congrFun h i)
end Formalism.L2.SG.Pf.SatGramActL
