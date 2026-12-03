-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LatDictK.dict_K
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:06:51.482098+00:00
-- url     : https://prove2.me/submissions/ee6289d2-77a8-442d-a5c4-cf694aebca09

import Mathlib
import Definitions.hex_ed.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_AdmNPf
import Definitions.hex_f8.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictAll
import Definitions.hex_ea.hex_c7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_KeyLemmaStatement
import Definitions.hex_4b.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDictK
import Theorems.hex_c9.hex_19.Thm_Formalism_L2_SG_Pf_LatDictK_crd_vOf
import Theorems.hex_d6.hex_46.Thm_PIW_AdelClassFin_lattice_map_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.LatDictK
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.LatDictK
theorem _root_.solution (a b : X.B.I.Gf) (S : Set (VS D).V)
    (ha : ∀ y, y ∈ S ↔ X.B.I.fmat a⁻¹ *ᵥ incl X.B.I (X.crd y) ∈ X.B.I.Lf)
    (hb : ∀ y, y ∈ S ↔ X.B.I.fmat b⁻¹ *ᵥ incl X.B.I (X.crd y) ∈ X.B.I.Lf) : a⁻¹ * b ∈ X.B.I.Kset := by
  have hL : PIW.AdelClassFin.abelian₂ X.B.I a = PIW.AdelClassFin.abelian₂ X.B.I b := by
    ext v
    show X.B.I.fmat a⁻¹ *ᵥ PIW.AdelClassFin.iv X.B.I v ∈ X.B.I.Lf ↔
      X.B.I.fmat b⁻¹ *ᵥ PIW.AdelClassFin.iv X.B.I v ∈ X.B.I.Lf
    have e : PIW.AdelClassFin.iv X.B.I v = incl X.B.I (X.crd (vOf X v)) := by rw [crd_vOf]; rfl
    rw [e]
    exact (ha _).symm.trans (hb _)
  obtain ⟨k, hk, hkeq⟩ := PIW.AdelClassFin.lattice_map_injective X.B.I a b hL
  rw [hkeq, ← mul_assoc, inv_mul_cancel, one_mul]
  exact hk
end Formalism.L2.SG.Pf.LatDictK
