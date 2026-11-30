-- Prove2me | solution 1 for GlobalTheory.PsiShiftProof.gam_phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:10:41.46122+00:00
-- url     : https://prove2.me/submissions/b9b184df-774a-47b9-9e14-6f0f28c81b16

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_37.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicExistsIff
import Definitions.hex_fb.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZpowSmulMem
import Definitions.hex_7e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompOneAddPowMul
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
import Theorems.hex_08.hex_fb.Thm_GlobalTheory_PsiShiftProof_phi_eq_subst
import Theorems.hex_38.hex_62.Thm_GlobalTheory_PsiShiftProof_gamPi_eq
import Theorems.hex_12.hex_5b.Thm_GlobalTheory_PsiLemmaCompare_gam_const
import Theorems.hex_16.hex_f0.Thm_GlobalTheory_PsiLemmaCompare_hom_ext
import Theorems.hex_e2.hex_83.Thm_GlobalTheory_PsiLemmaCompare_substHom_coe


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PsiShiftProof
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam GlobalTheory.PhiGam.Inh GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.OnePlusPowerCharacters GlobalTheory.PsiLemmaCompare
variable {k : Type} [Field k] {l : ℕ} [hl : Fact l.Prime] [CharP k l]
namespace GlobalTheory.PsiShiftProof
theorem _root_.solution (x : k⸨X⸩) : gamPi k l (phiPi k l x) = phiPi k l (gamPi k l x) := by
  have ha : PowerSeries.HasSubst ((1 + PowerSeries.X : k⟦X⟧) ^ l - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hb := PowerSeries.HasSubst.of_constantCoeff_zero' (gam_const (k := k) (l := l))
  have : (gamPi k l : k⸨X⸩ →+* k⸨X⸩).comp (phiPi k l) = (phiPi k l).comp (gamPi k l : k⸨X⸩ →+* k⸨X⸩) := by
    refine hom_ext fun a => ?_
    simp only [RingHom.comp_apply, RingHom.coe_coe, gamPi_eq, phi_eq_subst, substHom_coe]
    rw [PowerSeries.subst_comp_subst_apply ha hb, PowerSeries.subst_comp_subst_apply hb ha]
    congr 2
    rw [← PowerSeries.coe_substAlgHom ha, ← PowerSeries.coe_substAlgHom hb]
    simp only [map_sub, map_pow, map_add, map_one, PowerSeries.substAlgHom_X, add_sub_cancel, ← pow_mul, mul_comm]
  exact RingHom.congr_fun this x
end GlobalTheory.PsiShiftProof
