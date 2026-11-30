-- Prove2me | solution 1 for Formalism.L2.Host.CharEx.etaTExists_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:54:42.505548+00:00
-- url     : https://prove2.me/submissions/a7312a73-0572-4e6c-be41-038c4b2f681d

import Definitions.hex_85.hex_89.Def_Formalism_LocalToGlobal_UnitaryNorms_CharExGen
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Definitions.hex_a8.hex_f3.Def_Formalism_LocalToGlobal_UnitaryNorms_CharExHost
import Theorems.hex_96.hex_66.Thm_Formalism_L2_Host_CharEx_aF_mem
import Theorems.hex_30.hex_85.Thm_Formalism_L2_Host_CharEx_aFi_mem
import Theorems.hex_ba.hex_2e.Thm_Formalism_L2_Host_CharEx_resFin_eq
import Theorems.hex_6a.hex_9d.Thm_Formalism_L2_Host_CharEx_resInf_eq
import Theorems.hex_d1.hex_c5.Thm_Formalism_L2_Host_CharEx_localIdele_mem
import Theorems.hex_9e.hex_ee.Thm_Formalism_L2_Host_CharEx_infDiag_mem
import Theorems.hex_fb.hex_3a.Thm_Formalism_L2_Host_CharEx_classExp
import Theorems.hex_13.hex_c9.Thm_Formalism_L2_Host_CharEx_exists_hchar_eq_on

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
namespace Formalism.L2.Host
namespace CharEx
section Sub
variable {L : Type} [Field L] [NumberField L] (F : Type) [Field F] [NumberField F] [Algebra F L]
end Sub
section Loc
variable {L : Type} [Field L] [NumberField L]
end Loc
variable {R : Formalism.BasicNotions.Ranks} {H : Formalism.BasicNotions.Host R}
private theorem unitary_lemma {L : Type} [Field L] [NumberField L] (χ : HChar L)
    (h : ∀ u ∈ unitIdeles L, ‖((χ.1 u : ℂˣ) : ℂ)‖ = 1) : χ.IsUnitary := by
  obtain ⟨n, hn, hx⟩ := classExp L
  intro x
  obtain ⟨k, hk⟩ := hx x
  have hc : Continuous χ.1 ∧ ∀ k : Lˣ, χ.1 (diagUnits L k) = 1 := χ.2
  have h1 := h _ hk
  rw [map_mul, hc.2 k, mul_one, map_pow, Units.val_pow_eq_pow_val, norm_pow] at h1
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').1 h1
end CharEx
end Formalism.L2.Host
end
end

set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.L2.Host.CharEx
variable {R : Formalism.BasicNotions.Ranks} {H : Formalism.BasicNotions.Host R}
namespace Formalism.L2.Host.CharEx
theorem _root_.solution (hD : DivExtC) (hO : OpenUnits H.E) {Φ : Ideles H.E →* ℂˣ} (hq : EtaTQ (H := H) Φ) :
    EtaTExists H := by
  obtain ⟨χ, hχ⟩ := exists_hchar_eq_on hD hO (unitF (L := H.E) H.F)
    (le_sup_left : unitIdeles H.E ≤ unitIdeles H.E ⊔ idF (L := H.E) H.F) Φ hq.cont hq.glob
  have hU : ∀ u ∈ unitIdeles H.E, χ.1 u = Φ u := fun u hu => hχ u (Subgroup.mem_sup_left hu)
  refine ⟨χ, ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩⟩
  · exact unitary_lemma χ fun u hu => by rw [hU u hu]; exact hq.unitU u hu
  · intro v x hx
    show χ.1 (localIdele H.E v x) = 1
    rw [hU _ (localIdele_mem hx)]
    exact hq.unr v x hx
  · intro v k
    rw [resFin_eq H.F χ v k, hχ _ (aF_mem H.F v k)]
    exact hq.resFin v k
  · intro w k
    rw [resInf_eq H.F χ w k, hχ _ (aFi_mem H.F w k)]
    exact hq.resInf w k
  · intro k
    show ((χ.1 (infDiag k) : ℂˣ) : ℂ) = _
    rw [hU _ (infDiag_mem k)]
    convert hq.inf k using 2
end Formalism.L2.Host.CharEx
