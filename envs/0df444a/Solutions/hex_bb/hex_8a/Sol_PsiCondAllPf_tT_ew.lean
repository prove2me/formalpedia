-- Prove2me | solution 1 for PsiCondAllPf.tT_ew
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:08:31.812074+00:00
-- url     : https://prove2.me/submissions/62c9cce5-0287-49c7-8472-209df9bd8a0f

import Mathlib
import Definitions.hex_e7.hex_5a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TypedLoc
import Definitions.hex_a1.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictRing
import Definitions.hex_d2.hex_7d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_EmbeddingTraceSumAlt_NormUnitsOfCalculation
import Definitions.hex_67.hex_d0.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PsiCondAll
import Theorems.hex_ff.hex_1a.Thm_PsiCondAllPf_tT_at
import Theorems.hex_c4.hex_e9.Thm_Formalism_UG_P_afsplitI_ne
import Theorems.hex_37.hex_3b.Thm_Formalism_UG_P_afsplitI_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct nonZeroDivisors
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Formalism.MainNotions.S
open PsiCondAllPf
variable (I : AutInst)
namespace PsiCondAllPf
theorem _root_.solution (ew : I.E ⊗[I.F] Af I.F) (v : HeightOneSpectrum (𝓞 I.F))
    (htr : Formalism.L2.SG.Pf.TypedLoc.trV I v (Formalism.UG.prV (E := I.E) v ew) = 1) (o : v.adicCompletion I.F) :
    PI.ScPsiExists.UnitaryGroupMassFormula.tT (PI.ScPsiExists.UnitaryGroupMassFormula.tau I.cm.fixed)
      (ew * ((1 : I.E) ⊗ₜ[I.F] Formalism.UG.P.afsplitI v o)) = Formalism.UG.P.afsplitI v o := by
  ext w
  rw [tT_at, map_mul]
  have hp : Formalism.UG.prV (E := I.E) w ((1 : I.E) ⊗ₜ[I.F] Formalism.UG.P.afsplitI v o) =
      (1 : I.E) ⊗ₜ[I.F] (Formalism.UG.P.afsplitI v o w) := rfl
  rw [hp]
  by_cases h : w = v
  · subst h
    rw [Formalism.UG.P.afsplitI_self, mul_comm, Formalism.L2.SG.Pf.TypedLoc.trV_mul_tmul, htr, mul_one]
  · rw [Formalism.UG.P.afsplitI_ne v w h, TensorProduct.tmul_zero, mul_zero, map_zero]
end PsiCondAllPf
