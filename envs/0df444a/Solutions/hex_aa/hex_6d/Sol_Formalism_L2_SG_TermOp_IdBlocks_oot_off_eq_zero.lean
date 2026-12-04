-- Prove2me | solution 1 for Formalism.L2.SG.TermOp.IdBlocks.oot_off_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:38:48.771246+00:00
-- url     : https://prove2.me/submissions/bb905e80-c871-41a4-8566-19d6e3483434

import Definitions.hex_6e.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_KExpCut
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_f4.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHNeat
import Definitions.hex_f1.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdBlocks
import Theorems.hex_0c.hex_a4.Thm_Formalism_L2_SG_TermOp_IdBlocks_cross_zero
import Theorems.hex_16.hex_8b.Thm_Formalism_L2_SG_TermOp_IdBlocks_norm_psiInfU
import Theorems.hex_0c.hex_31.Thm_Formalism_L2_SG_TermOp_IdBlocks_nh_mem
import Theorems.hex_2c.hex_46.Thm_Formalism_L2_SG_TermOp_IdBlocks_isClosed_Hinf
import Theorems.hex_b4.hex_76.Thm_Formalism_L2_SG_TermOp_IdBlocks_piU_aesm
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_01.hex_67.Thm_Formalism_MainNotions_BridgeLemma_LocGen_mul
import Theorems.hex_85.hex_2e.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InA_mul
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate ENNReal InnerProductSpace
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.IdBlocks
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp.KExpCut
variable {D : D7} {X : HidaSetting D} {u u' : D.what₂.Word}
  {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)} {F0' : FlagG (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)}
  {what₂ rows' : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
namespace Formalism.L2.SG.TermOp.IdBlocks
theorem _root_.solution (t : GTerm X u u' F0 F0' what₂ rows') (hΩ : IsSFund X.B.I (ROinf t) (FundOf t))
    (hOI : OOInt (Formalism.L2.SG.ProjRows.muInf X.B.I) (FundOf t) (X.Wu u) (X.Wu u') t.pt.1)
    (hHf : X.muH u Set.univ ≠ ⊤)
    (hS : ∀ s ∈ X.SinfU u, t.pt.1⁻¹ * s * t.pt.1 ∈ X.SinfU u' ∧
      X.psiInfU u' (t.pt.1⁻¹ * s * t.pt.1) = X.psiInfU u s)
    (hN : ∀ n ∈ X.NinfU u, t.pt.1⁻¹ * n * t.pt.1 ∈ X.NinfU u')
    (hne : ∀ T : X.Vpi u' →ₗ[ℂ] X.Vpi u, (∀ h ∈ ((Hinf X u : Subgroup X.B.I.Ginf) : Set X.B.I.Ginf), ∀ x,
      T (X.piU u' (t.pt.1⁻¹ * h * t.pt.1) x) = X.piU u h (T x)) → T = 0)
    (hRc : (ROinf t).Countable) (hRm : ∀ a ∈ ROinf t, ∀ b ∈ ROinf t, a * b ∈ ROinf t)
    (hRi : ∀ a ∈ ROinf t, a⁻¹ ∈ ROinf t) (hRN : ROinf t ⊆ X.NinfU u) :
    OOt t = 0 := by
  haveI : SigmaFinite (X.muN u) := (X.muN_haar u).1
  haveI : IsFiniteMeasure (X.muH u) := ⟨hHf.lt_top⟩
  set γ := t.pt.1 with hγ
  have hSH : ∀ h ∈ ((Hinf X u : Subgroup X.B.I.Ginf) : Set X.B.I.Ginf), h ∈ X.SinfU u :=
    fun h hh => hinf_le_sinf X u h hh
  have hσs : ∀ x, AEStronglyMeasurable (fun g => X.piU u' (γ⁻¹ * g * γ) x) (X.muH u) := by
    intro x
    have hc : ContinuousOn (fun g => X.piU u' (γ⁻¹ * g * γ) x) ((Hinf X u : Subgroup X.B.I.Ginf) : Set X.B.I.Ginf) :=
      ((X.piU_rep u').2.2.2.2 x).comp ((continuous_const.mul continuous_id).mul continuous_const).continuousOn
        (fun g hg => (hS g (hSH g hg)).1)
    have hm := hc.aestronglyMeasurable (μ := X.muH u) (isClosed_Hinf u).measurableSet
    have hae : ∀ᵐ g ∂(X.muH u), g ∈ ((Hinf X u : Subgroup X.B.I.Ginf) : Set X.B.I.Ginf) := by
      rw [ae_iff]; exact (X.muH_haar u).2.2.1
    rwa [Measure.restrict_eq_self_of_ae_mem hae] at hm
  have hW' : ∀ s ∈ X.SinfU u, ∀ x, X.Wu u' (γ⁻¹ * (s * x)) =
      X.psiInfU u s • X.piU u' (γ⁻¹ * s * γ) (X.Wu u' (γ⁻¹ * x)) := by
    intro s hs x
    rw [show γ⁻¹ * (s * x) = γ⁻¹ * s * γ * (γ⁻¹ * x) by group, (X.Wu_spec u').1 _ (hS s hs).1]
    exact congrArg (fun c : ℂ => c • X.piU u' (γ⁻¹ * s * γ) (X.Wu u' (γ⁻¹ * x))) (hS s hs).2
  have e1 : OOt t = ∫ x in FundOf t, (innerSL ℂ (X.Wu u' (γ⁻¹ * x))).smulRight (X.Wu u x)
      ∂(Formalism.L2.SG.ProjRows.muInf X.B.I) := rfl
  rw [e1]
  exact cross_zero (Formalism.L2.SG.ProjRows.muInf X.B.I) (X.muN u) (X.muH u) (X.nuQ u) (X.SinfU u) (X.NinfU u)
    ((Hinf X u : Subgroup X.B.I.Ginf) : Set X.B.I.Ginf) (ROinf t) (FundOf t) (X.piU u)
    (fun s => X.piU u' (γ⁻¹ * s * γ)) (X.psiInfU u) (X.Wu u) (fun x => X.Wu u' (γ⁻¹ * x))
    (X.nuQ_weil u) (fun s hs v => (hs v).1) hSH (fun n hn h hh => nh_mem u n h hn hh)
    (X.piU_rep u).2.1 (X.piU_rep u).2.2.2.1
    (fun a ha b hb => by
      show X.piU u' (γ⁻¹ * (a * b) * γ) = X.piU u' (γ⁻¹ * a * γ) * X.piU u' (γ⁻¹ * b * γ)
      rw [show γ⁻¹ * (a * b) * γ = (γ⁻¹ * a * γ) * (γ⁻¹ * b * γ) by group]
      exact (X.piU_rep u').2.1 _ (hS a ha).1 _ (hS b hb).1)
    (fun n hn => (X.piU_rep u').2.2.2.1 _ (hN n hn))
    (fun g hg => (X.piU_rep u).2.2.1 g (hSH g hg))
    (fun g hg => (X.piU_rep u').2.2.1 _ (hS g (hSH g hg)).1)
    (fun s _ => norm_psiInfU u s) (X.Wu_spec u).1
    (fun s hs x => hW' s hs x) (X.Wu_spec u).2.2.1
    ((X.Wu_spec u').2.2.1.comp (continuous_const.mul continuous_id))
    (X.muN_haar u).2.2.1 (X.muH_haar u).2.2.1 (fun g hg => (X.muH_haar u).2.2.2 g hg)
    (piU_aesm u) hσs hne hRc hRm hRi (fun a ha => (X.muN_haar u).2.2.2 a (hRN ha)) hΩ hOI
end Formalism.L2.SG.TermOp.IdBlocks
