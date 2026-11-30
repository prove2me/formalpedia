-- Prove2me | solution 1 for Formalism.L2.Host.CharEx.mu0Exists_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:54:43.081139+00:00
-- url     : https://prove2.me/submissions/5acd744a-4251-4b97-a8aa-7c978715dff7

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
import Theorems.hex_b4.hex_f9.Thm_Formalism_L2_Host_PiBar_overP
import Theorems.hex_56.hex_49.Thm_Formalism_L2_Host_isUnitAt_nat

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
theorem _root_.solution (hD : DivExtC) (hO : OpenUnits H.E) {P : PiBar H} {W : Omg H} {e : R.Psi → ℚ} {j : ℕ}
    {Φ : Ideles H.E →* ℂˣ} (hq : Mu0Q P W e j Φ) : Mu0Exists P W e j := by
  obtain ⟨χ, hχ⟩ := exists_hchar_eq_on hD hO (unitF (L := H.E) H.F)
    (le_sup_left : unitIdeles H.E ≤ unitIdeles H.E ⊔ idF (L := H.E) H.F) Φ hq.cont hq.glob
  have hU : ∀ u ∈ unitIdeles H.E, χ.1 u = Φ u := fun u hu => hχ u (Subgroup.mem_sup_left hu)
  refine ⟨χ, ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩⟩
  · exact unitary_lemma χ fun u hu => by rw [hU u hu]; exact hq.unitU u hu
  · intro v k
    rw [resFin_eq H.F χ v k, hχ _ (aF_mem H.F v k)]
    exact hq.trivFin v k
  · intro w k
    rw [resInf_eq H.F χ w k, hχ _ (aFi_mem H.F w k)]
    exact hq.trivInf w k
  · obtain ⟨n, hn, hk⟩ := hq.inf
    refine ⟨n, hn, fun k => ?_⟩
    show ((χ.1 (infDiag k) : ℂˣ) : ℂ) = _
    rw [hU _ (infDiag_mem k)]
    convert hk k using 2
  · intro v hv x hx
    show χ.1 (localIdele H.E v x) = 1
    rw [hU _ (localIdele_mem hx)]
    exact hq.unr v hv x hx
  · intro v x hx hle
    show χ.1 (localIdele H.E v x) = 1
    rw [hU _ (localIdele_mem hx)]
    exact hq.tame v x hx hle
  · intro k w hw a ha x hxa
    show χ.1 (localIdele H.E w (atFin w x)) = _
    rw [hU _ (localIdele_mem (isUnitAt_nat (P.overP hw) ha hxa))]
    exact hq.atg k w hw a ha x hxa
end Formalism.L2.Host.CharEx
