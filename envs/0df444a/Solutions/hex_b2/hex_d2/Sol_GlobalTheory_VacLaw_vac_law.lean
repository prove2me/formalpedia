-- Prove2me | solution 1 for GlobalTheory.VacLaw.vac_law
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:05:47.263744+00:00
-- url     : https://prove2.me/submissions/81e743b7-b8de-4bc7-9870-0d4fc94e768a

import Mathlib
import Definitions.hex_41.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameOnOne
import Definitions.hex_5d.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLocalProductsTendstoFrameStabiliserStatement
import Definitions.hex_55.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilVacuumEqResidueCharDetSmulStatement
import Definitions.hex_f3.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEqMulOfResSNeOne
import Definitions.hex_1c.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilActionVacuumEqResidueDetCharOfFrameStabilize
import Theorems.hex_28.hex_3c.Thm_GlobalTheory_T_weil_vacuum_eq_residueChar_det_smul
import Theorems.hex_4d.hex_14.Thm_GlobalTheory_VacLaw_detScal_one
import Theorems.hex_72.hex_d5.Thm_GlobalTheory_VacLaw_law_of_local
import Theorems.hex_eb.hex_2b.Thm_GlobalTheory_VacLaw_suppPl_one
import Theorems.hex_46.hex_6f.Thm_GlobalTheory_VacLaw_vacScal_eq
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.StepLaw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.VacLaw
variable {D : D7}
theorem solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (χS χT : (AE D)ˣ →* Circle) (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)) (θ : InfFam D) (sS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ) (sT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ) (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)) (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)) (βS : GL (Fin S.rank) (Lev.EAf D)) (βT : GL (Fin T.rank) (Lev.EAf D)) (e : AE D) (P : Finset (Pl D.host.E)) (cS cT : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ) (f : WO S T → ℂ), IsWeilDatumO ψ S T χS χT om → IsInfFam θ → S.SigOK → T.SigOK → (∀ τ, IsCartanInv (gramAt D S τ) (sS τ)) → (∀ τ, IsCartanInv (gramAt D T τ) (sT τ)) → IsSelfDualC S ΛS → IsSelfDualC T ΛT → IsFrame βS ΛS → IsFrame βT ΛT → IsIdemSum e P → TameOn χS e P cS → TameOn χT e P cT → (∀ v ε, NonSplitAt D v ε → UnramAt ε χS → UnramAt ε χT → FixesVacAt ψ S T ΛS ΛT om v ε) → IsVacO ψ θ S T sS sT ΛS ΛT f → ∀ g ∈ GfC S, ∀ h ∈ GfC T, finE S g ∈ St βS → finE T h ∈ St βT → om (g, h) f = vacScal βS βT P cS cT g h • f := by
  intro D ψ S T χS χT om θ sS sT ΛS ΛT βS βT e P cS cT f hW hθ hS hT hsS hsT hΛS hΛT hfS hfT he htS htT hfx hvac g hg h hh hgS hhT

  have loc := GlobalTheory.T.weil_vacuum_eq_residueChar_det_smul D ψ S T χS χT om θ sS sT ΛS ΛT βS βT e P cS cT f hW hθ hS hT hsS hsT hΛS hΛT hfS hfT he
    htS htT hfx hvac

  have hcont : ∀ w, Continuous fun p : GA D S × GA D T => om p f w := hW.9 f hvac.2.2
  have hS1 : finE S 1 ∈ St βS := by
    rw [map_one]
    exact (St βS).one_mem
  have hT1 : finE T 1 ∈ St βT := by
    rw [map_one]
    exact (St βT).one_mem

  have lawS : ∀ k ∈ GfC S, finE S k ∈ St βS →
      om (k, 1) f = ((detScal S βS P (fun PP => (cT PP)⁻¹) k : ℂˣ) : ℂ) • f :=
    law_of_local S βS e P (fun PP => (cT PP)⁻¹) (om.comp (MonoidHom.inl (GA D S) (GA D T))) f he
      (fun w => (hcont w).comp (continuous_id.prodMk continuous_const)) (by
        intro k hk hkS v ε hv hsupp
        have hl := loc k hk 1 (GfC T).one_mem hkS hT1 v ε hv hsupp (suppPl_one ε T)
        rw [vacScal_eq, detScal_one, Units.val_one, mul_one] at hl
        exact hl)

  have lawT : ∀ k ∈ GfC T, finE T k ∈ St βT → om (1, k) f = ((detScal T βT P cS k : ℂˣ) : ℂ) • f :=
    law_of_local T βT e P cS (om.comp (MonoidHom.inr (GA D S) (GA D T))) f he
      (fun w => (hcont w).comp (continuous_const.prodMk continuous_id)) (by
        intro k hk hkT v ε hv hsupp
        have hl := loc 1 (GfC S).one_mem k hk hS1 hkT v ε hv (suppPl_one ε S) hsupp
        rw [vacScal_eq, detScal_one, Units.val_one, one_mul] at hl
        exact hl)

  have hsplit : ((g, h) : GA D S × GA D T) = (g, 1) * (1, h) := by
    simp
  rw [hsplit, om.map_mul, Module.End.mul_apply, lawT h hh hhT, LinearMap.map_smul, lawS g hg hgS, smul_smul, vacScal_eq,
    mul_comm]
