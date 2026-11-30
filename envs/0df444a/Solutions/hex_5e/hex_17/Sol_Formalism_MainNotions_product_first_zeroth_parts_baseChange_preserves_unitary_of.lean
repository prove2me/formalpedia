-- Prove2me | solution 1 for Formalism.MainNotions.product_first_zeroth_parts.baseChange_preserves_unitary_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:38:17.478736+00:00
-- url     : https://prove2.me/submissions/2ba145b7-8367-4c17-a318-78a811550902

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_31.hex_02.Def_Formalism_GL3MeanSquares_PrimeOrderRamificationResults
import Definitions.hex_a8.hex_3f.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_OrthSum
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_aa.hex_da.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Pc
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Theorems.hex_05.hex_3e.Thm_Formalism_MainNotions_product_first_zeroth_parts_Unf_DU
import Theorems.hex_40.hex_a7.Thm_Formalism_MainNotions_product_first_zeroth_parts_Unf_adjoint
import Theorems.hex_7b.hex_ab.Thm_Formalism_MainNotions_product_first_zeroth_parts_ram_of
import Theorems.hex_34.hex_ea.Thm_Formalism_MainNotions_product_first_zeroth_parts_dia_rat
import Theorems.hex_ef.hex_c9.Thm_Formalism_MainNotions_product_first_zeroth_parts_dia_S
import Theorems.hex_49.hex_1c.Thm_Formalism_MainNotions_product_first_zeroth_parts_mem_ramSub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts
open Formalism.BasicNotions Classical NumberField
open Formalism.LogVandermondeBounds.product_first_zeroth_parts (pair opU opD nmV nmP trV trP opGs opGsStar opFF diaP diaV)
variable (D : D7) (u : D.what₂.Word)
attribute [instance] Unf.LcFin
variable {D u}
variable (D u)
variable {D u}
variable (D u)
variable {D u}
namespace Formalism.MainNotions.product_first_zeroth_parts
theorem _root_.solution (hF : FiSt D u) (hM : DiaMul D u) (hX : CrossDia D u) (hU : UnfAll D u) (hC : UComm D u)
    (h4 : IntAtT D u) (h5 : IntOffT D u) (hR : Rat0 D u) : Conclusion1 D u := by
  have ram := ram_of hF hM hX hU
  refine ⟨hF, hC, fun i hi v φ hφ ψ hψ => ?_, h4, h5, fun i hi v φ hφ => ?_, fun v x hx => ?_, fun w hw v => ?_, ram⟩
  · obtain ⟨H⟩ := hU i hi v
    exact H.adjoint hφ hψ (hF i hi v φ hφ).1 (hF i hi v ψ hψ).2.1
  · obtain ⟨H⟩ := hU i hi v
    exact H.DU hφ (hF i hi v φ hφ).1
  · have r := ram 0 (Nat.zero_le _) v _ (mem_ramSub.mp hx)
    refine ⟨?_, ?_, fun a => ?_⟩
    · obtain ⟨y, hy⟩ := (hR v).1 x
      exact ⟨y, mem_ramSub.mpr (hy ▸ r.1), hy⟩
    · obtain ⟨y, hy⟩ := (hR v).2 x
      exact ⟨y, mem_ramSub.mpr (hy ▸ r.2.1), hy⟩
    · obtain ⟨y, hy⟩ := dia_rat v a x
      exact ⟨y, mem_ramSub.mpr (hy ▸ r.2.2.1 a), hy⟩
  · refine ⟨fun x hx => ?_, fun x hx => ?_, fun a x hx => ?_⟩
    · have r := ram 0 (Nat.zero_le _) v _ (mem_ramSub.mp hx.2)
      obtain ⟨y, hyS, hy⟩ := (h5 0 (Nat.zero_le _) w hw v).1 x hx.1
      exact ⟨y, ⟨hyS, mem_ramSub.mpr (hy ▸ r.1)⟩, hy⟩
    · have r := ram 0 (Nat.zero_le _) v _ (mem_ramSub.mp hx.2)
      obtain ⟨y, hyS, hy⟩ := (h5 0 (Nat.zero_le _) w hw v).2 x hx.1
      exact ⟨y, ⟨hyS, mem_ramSub.mpr (hy ▸ r.2.1)⟩, hy⟩
    · have r := ram 0 (Nat.zero_le _) v _ (mem_ramSub.mp hx.2)
      obtain ⟨y, hyS, hy⟩ := dia_S w v a x hx.1
      exact ⟨y, ⟨hyS, mem_ramSub.mpr (hy ▸ r.2.2.1 a)⟩, hy⟩
end Formalism.MainNotions.product_first_zeroth_parts
