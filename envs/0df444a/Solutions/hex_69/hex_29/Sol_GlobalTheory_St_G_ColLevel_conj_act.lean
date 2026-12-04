-- Prove2me | solution 1 for GlobalTheory.St.G.ColLevel.conj_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T03:36:21.025203+00:00
-- url     : https://prove2.me/submissions/4c1e7112-a19b-4fd3-89de-8a218d36bab9

import Mathlib
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_66.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FrLink
import Definitions.hex_ac.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicColumnLatticeEqSpanPartTransportedFrameStatement
import Definitions.hex_11.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCoprimeProjectionAdelicLatticeIntoColumnsStatement
import Definitions.hex_46.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnsGroupFixesAdelicLatticeIffColumnsLatticeStatement
import Definitions.hex_3b.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemColumnLevelIffMemLinkedFrameLevel
import Theorems.hex_b5.hex_e4.Thm_GlobalTheory_St_G_ColLevel_fmat_mul
import Theorems.hex_da.hex_44.Thm_GlobalTheory_St_G_ColLevel_fmat_mul_inv
import Theorems.hex_00.hex_1a.Thm_Formalism_L2_SG_Pf_unitaryCongruence_fmat_mul
import Theorems.hex_71.hex_6f.Thm_Formalism_L2_SG_PoincareInHH_Cut_fmat_mul_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.ColLevel
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word) (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V)
  (ιA : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F ≃+* D.host.E ⊗[D.host.F] Ad D.host.F)
variable {X u wt ιA}
namespace GlobalTheory.St.G.ColLevel
theorem _root_.solution (a h : X.B.I.Gf) (v : VA X.B.I) :
    X.B.I.fmat a *ᵥ ((X.B.I.fmat (a⁻¹ * h * a) - 1) *ᵥ v) =
      (X.B.I.fmat h - 1) *ᵥ (X.B.I.fmat a *ᵥ v) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, fmat_mul, fmat_mul, mul_sub, mul_one, sub_mul, one_mul,
    ← mul_assoc, ← mul_assoc, fmat_mul_inv, one_mul]
end GlobalTheory.St.G.ColLevel
