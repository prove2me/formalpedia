-- Prove2me | solution 1 for Formalism.L2.Host.CT.transport_hasInf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T03:28:10.345523+00:00
-- url     : https://prove2.me/submissions/5a86a9c6-44cd-49bf-a615-f8c0d0762a10

import Mathlib
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_26.hex_01.Def_Formalism_LocalToGlobal_UnitaryNorms_UnrAe
import Definitions.hex_a1.hex_88.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTransport
import Theorems.hex_e3.hex_af.Thm_Formalism_L2_Host_CT_transport_inf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open Formalism Formalism.L2 Formalism.L2.Host Formalism.L2.Host.CT
open MonoidWithZeroHom MonoidWithZeroHom.ValueGroup₀
variable {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L]
namespace Formalism.L2.Host.CT
theorem _root_.solution (j : E ≃+* L) (χ : HChar L) {I : Type} [Fintype I] (φ : I → E →+* ℂ) (n : I → ℤ) :
    (transport j χ).HasInf φ n ↔ χ.HasInf (fun i => (φ i).comp j.symm.toRingHom) n := by
  constructor
  · intro h k'
    have h2 := h (Units.map j.symm.toMonoidHom k')
    rw [transport_inf] at h2
    have e : Units.map j.toMonoidHom (Units.map j.symm.toMonoidHom k') = k' := by
      ext
      simp
    rw [e] at h2
    simpa using h2
  · intro h k
    rw [transport_inf, h]
    simp
end Formalism.L2.Host.CT
