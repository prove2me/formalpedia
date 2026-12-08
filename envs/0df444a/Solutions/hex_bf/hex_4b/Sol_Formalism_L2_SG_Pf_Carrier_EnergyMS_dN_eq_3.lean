-- Prove2me | solution 3 for Formalism.L2.SG.Pf.Carrier.EnergyMS.dN_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:27:16.98493+00:00
-- url     : https://prove2.me/submissions/a1f085a3-37ac-4f80-85df-8e0d383fbf3d

import Mathlib
import Definitions.hex_ef.hex_93.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyMS
import Definitions.hex_2f.hex_6c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyMSLeaf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S IsDedekindDomain Function
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.EnergyMS
open Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem solution {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (v : PlX X) :
    dN X v = ((Nat.castRingHom ℝ : ℕ →* ℝ).comp (Ideal.absNorm : Ideal (𝓞 X.B.I.F) →*₀ ℕ).toMonoidHom)
      (v.maxPowDividing (differentIdeal ℤ (𝓞 X.B.I.F))) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold X.B.I.F; try unfold toMonoidHom; try unfold v.maxPowDividing; first | rfl | omega | ring | norm_num | simp_all | grind)
