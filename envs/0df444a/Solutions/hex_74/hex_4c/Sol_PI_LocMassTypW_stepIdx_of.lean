-- Prove2me | solution 1 for PI.LocMassTypW.stepIdx_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:33:26.394228+00:00
-- url     : https://prove2.me/submissions/05d5d0a4-f01e-48af-9824-3dc684cb5750

import Definitions.hex_6a.hex_ae.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IdxGrp
import Definitions.hex_0b.hex_78.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IdxAbs
import Definitions.hex_39.hex_fb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_IsTopRingTens
import Definitions.hex_61.hex_bd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IdxStep
import Theorems.hex_61.hex_10.Thm_PI_LocMassTypW_natCast_ne
import Theorems.hex_05.hex_c0.Thm_PI_LocMassTypW_ssub_of
import Theorems.hex_f4.hex_07.Thm_PI_LocMassTypW_kgv_one
import Theorems.hex_84.hex_0d.Thm_PI_LocMassTypW_knat_mul
import Theorems.hex_7d.hex_b4.Thm_PI_LocMassTypW_knat_cong
import Theorems.hex_cd.hex_7a.Thm_PI_LocMassTypW_uo_add
import Theorems.hex_46.hex_fb.Thm_PI_LocMassTypW_phi_spec
import Theorems.hex_5a.hex_58.Thm_PI_LocMassTypW_sdE_inv
import Theorems.hex_f6.hex_27.Thm_PI_LocMassTypW_cong_iff
import Theorems.hex_57.hex_4c.Thm_PI_LocMassTypW_idx_abs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypW
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.LocVol MeasureTheory NumberField
  IsDedekindDomain
open scoped TensorProduct Classical
namespace PI.LocMassTypW
theorem _root_.solution (hL : CongruenceSubgroupLift) (hU : KUnip1) (hM : CongruenceSubgroupMeasurable) (hMU : MeasUOg) (hC : CountUOg) :
    StepIdx := by
  intro F E _ _ _ _ _ σ n J ψ v r g P Λ T μG μS0 hStd hP hSD hUn hg hgv hN hEta hPr hμG hLat hμS0 hS0
  have hyp : IdxHyp σ J ψ v g P Λ T μS0 := ⟨hStd, hP, hSD, hUn, hg, hgv, hN, hEta, hPr, hLat, hμS0, hS0⟩
  have hg0 : (g : Fv F v) ≠ 0 := natCast_ne hg
  haveI := hC (E := E) v r g hg
  haveI := sdE_inv (E := E) ψ v (UIdx r)
  have hNK : ∀ x ∈ Formalism.L2.SG.TypedSets.Knatv σ J Λ P g v, ∀ k ∈ principalCongruenceSubgroupAlt σ J v Λ g P,
      x * k ∈ Formalism.L2.SG.TypedSets.Knatv σ J Λ P g v :=
    fun x hx k hk => knat_mul hx (hL σ J ψ v g P Λ T μS0 hyp hk)
  have hφ : ∀ x ∈ Formalism.L2.SG.TypedSets.Knatv σ J Λ P g v, phi σ J v Λ g P x ∈ UO (E := E) v r :=
    fun x hx => (phi_spec (knat_cong hPr hx)).1
  have hco : ∀ x ∈ Formalism.L2.SG.TypedSets.Knatv σ J Λ P g v, ∀ y ∈ Formalism.L2.SG.TypedSets.Knatv σ J Λ P g v,
      x⁻¹ * y ∈ principalCongruenceSubgroupAlt σ J v Λ g P ↔ -phi σ J v Λ g P x + phi σ J v Λ g P y ∈ UOgS (E := E) v g r :=
    fun x hx y hy => cong_iff hSD hPr hg0 hx.1 hy.1 (phi_spec (knat_cong hPr hx)).2
      (phi_spec (knat_cong hPr hy)).2
  have hsur : ∀ u ∈ UO (E := E) v r, ∃ x ∈ Formalism.L2.SG.TypedSets.Knatv σ J Λ P g v,
      -phi σ J v Λ g P x + u ∈ UOgS (E := E) v g r := by
    intro u hu
    obtain ⟨s, hsK, hs⟩ := hU σ J ψ v g P Λ T μS0 hyp u hu
    have hsN : s ∈ Formalism.L2.SG.TypedSets.Knatv σ J Λ P g v :=
      ⟨hsK, s, 1, ssub_of P hs, hsK, kgv_one, (mul_one s).symm⟩
    have hcs : Cong σ J v Λ g P s u := fun b => ⟨0, Submodule.zero_mem _, by
      rw [smul_zero, sub_eq_zero]
      show sc (E := E) v (alp v r b) • lin (Fv F v) σ J s (ratV (F := F) (Fv F v) (F0 P b)) =
        sc (E := E) v (alp v r b) • ∑ a, uMat v u a b • ratV (F := F) (Fv F v) (F0 P a)
      rw [hs b]⟩
    refine ⟨s, hsN, (cong_iff hSD hPr hg0 hsK hsK (phi_spec (knat_cong hPr hsN)).2 hcs).1 ?_⟩
    rw [inv_mul_cancel]
    exact (principalCongruenceSubgroupAlt σ J v Λ g P).one_mem
  haveI : BorelSpace (Fv F v ⊗[F] E) := ⟨rfl⟩
  haveI : MeasurableAdd (Fv F v ⊗[F] E) := inferInstance
  haveI : MeasurableAdd (UIdx r → Fv F v ⊗[F] E) := inferInstance
  have key := idx_abs μG (sdE (E := E) ψ v (UIdx r)) (principalCongruenceSubgroupAlt σ J v Λ g P)
    (hM σ J ψ v g P Λ T μS0 hyp) (UOgS (E := E) v g r) (hMU (E := E) v r g hg)
    (Formalism.L2.SG.TypedSets.Knatv σ J Λ P g v) (UO (E := E) v r) (phi σ J v Λ g P)
    hNK (fun u hu b hb => uo_add hg0 hu hb) hφ hco hsur
  have := congrArg ENNReal.toReal key
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul] at this
  exact this
end PI.LocMassTypW
