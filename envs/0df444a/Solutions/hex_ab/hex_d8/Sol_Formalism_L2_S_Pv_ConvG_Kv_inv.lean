-- Prove2me | solution 1 for Formalism.L2.S.Pv.ConvG.Kv_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:15:00.047927+00:00
-- url     : https://prove2.me/submissions/5454688b-87e5-4108-9844-172aab000233

import Mathlib
import Definitions.hex_56.hex_6d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_ConvGGlob
import Definitions.hex_ea.hex_21.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WuDecayAll
import Definitions.hex_aa.hex_d9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_SettingExistsOfGap
import Definitions.hex_55.hex_f3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WFLStepsLocHNProps
import Definitions.hex_d3.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_ConvGOne
import Theorems.hex_52.hex_51.Thm_Formalism_L2_S_Pv_ConvG_Kv_eq
import Theorems.hex_6e.hex_65.Thm_Formalism_L2_SG_Pf_WuDec_Hloc_sub
import Theorems.hex_3d.hex_f5.Thm_Formalism_L2_SG_Pf_WuDec_Nloc_sub
import Theorems.hex_a3.hex_4c.Thm_Formalism_L2_SG_Pf_WuDec_mul_mem_Sloc
import Theorems.hex_1f.hex_6f.Thm_Formalism_L2_SG_Pf_WuDec_norm_Wloc_inv
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_ac.hex_3b.Thm_PI_UnitaryGroupMassFormula_PhConvProj_SelfAdj_inner_map_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped InnerProductSpace ENNReal
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.ConvG
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.Pf.EnergyAbs Formalism.L2.S.Pv.EnergyAbs
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
namespace Formalism.L2.S.Pv.ConvG
theorem _root_.solution (w : D.what₂.Word) (v : InfinitePlace X.B.I.F) (m : Formalism.REAL.UJ (X.B.I.ε v))
    (hm : m ∈ Formalism.L2.SG.Pf.WuDec.Nloc X w v) (h : Formalism.REAL.UJ (X.B.I.ε v)) (hh : h ∈ Formalism.L2.SG.Pf.WuDec.Hloc X w v)
    (x : Formalism.REAL.UJ (X.B.I.ε v)) : Kv X w v (m * h * x) = Kv X w v x := by
  have hg : m * h ∈ Formalism.L2.SG.Pf.WuDec.Sloc X w v :=
    Formalism.L2.SG.Pf.WuDec.mul_mem_Sloc (X := X) (u := w) v
      (Formalism.L2.SG.Pf.WuDec.Nloc_sub (X := X) (u := w) v hm)
      (Formalism.L2.SG.Pf.WuDec.Hloc_sub (X := X) (u := w) v hh)
  set g := m * h with hgdef
  have hn : ∀ y, ‖X.Wloc w v (g * y)‖ₑ = ‖X.Wloc w v y‖ₑ := fun y => by
    rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm,
      Formalism.L2.SG.Pf.WuDec.norm_Wloc_inv (X := X) (u := w) v hg y]
  have hinv : ∀ f : Formalism.REAL.UJ (X.B.I.ε v) → ℝ≥0∞,
      ∫⁻ b, f (g * b) ∂(Formalism.REAL.muG (X.B.I.ε v)) = ∫⁻ b, f b ∂(Formalism.REAL.muG (X.B.I.ε v)) := by
    intro f
    unfold Formalism.REAL.muG
    exact lintegral_mul_left_eq_self f g
  have hU := (X.ds v).2.2.1
  have hσmul : ∀ a b : Formalism.REAL.UJ (X.B.I.ε v),
      X.B.σ v (uMat (a * b)) = (X.B.σ v (uMat a)).comp (X.B.σ v (uMat b)) :=
    fun a b => hU.1.2 _ a.2 _ b.2
  have hiso : ∀ p q, ⟪X.B.σ v (uMat g) p, X.B.σ v (uMat g) q⟫_ℂ = ⟪p, q⟫_ℂ := by
    intro p q
    let L : X.B.H v →ₗᵢ[ℂ] X.B.H v :=
      ⟨(X.B.σ v (uMat g) : X.B.H v →ₗ[ℂ] X.B.H v), fun y => hU.2.1 _ g.2 y⟩
    exact L.inner_map_map p q
  rw [Kv_eq, Kv_eq, hn x]
  congr 1
  refine ((hinv (fun b => hv X v (g * x) b w)).symm).trans (lintegral_congr fun b => ?_)
  unfold hv
  rw [hn b]
  congr 2
  rw [hσmul g x, hσmul g b, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hiso]
end Formalism.L2.S.Pv.ConvG
