-- Prove2me | solution 1 for Formalism.MainNotions.S.Gauge.cd_density
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:39:37.988687+00:00
-- url     : https://prove2.me/submissions/8a3e0a56-23c0-40d0-8e3f-96ffcbbf0490

import Definitions.hex_2b.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeCdPfB
import Definitions.hex_ef.hex_29.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeCdPfA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
namespace Formalism.MainNotions.S.Gauge
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hcd : Formalism.BasicNotions.cdScaleTie D) {n P Q : ℕ} (ε : Fin n → Bool)
    (e : Fin P ⊕ Fin Q ≃ Fin n) (h1 : ∀ i, ε (e (Sum.inl i)) = true) (h2 : ∀ j, ε (e (Sum.inr j)) = false)
    (hD : L1BallDensity ε) (hM : L1BallMeasurable ε) (hL : LamVol ε e) (hS : SetEq ε e)
    {c : ℝ≥0∞} (hc : Formalism.BasicNotions.OmegaDensity (D.cd.cd P Q) c) :
    c = (D.s.cdScale n ε : ℝ≥0∞) * ENNReal.ofReal (gaugeU ε) := by
  obtain ⟨lam, hlam, ht⟩ := hc
  obtain ⟨s, hs, hMs⟩ := hM
  have hcongr : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (D.s.cdScale n ε : ℝ≥0∞) * (Formalism.REAL.muG ε (expC ε '' l1B ε r) / volume (l1B ε r)) =
      D.cd.cd P Q {g | ∃ X ∈ Formalism.BasicNotions.ballU P Q r,
        Formalism.BasicNotions.UpqT.mat g = NormedSpace.exp (X : Matrix (Fin P ⊕ Fin Q) (Fin P ⊕ Fin Q) ℂ)} /
        lam (Formalism.BasicNotions.ballU P Q r) := by
    filter_upwards [Ioo_mem_nhdsGT hs] with r hr
    rw [hL h1 h2 lam hlam r, ← hS h1 h2 r, ← hcd n ε P Q e h1 h2 _ (hMs r hr.2.le), Measure.smul_apply,
      smul_eq_mul, mul_div_assoc]
  exact tendsto_nhds_unique ht ((ENNReal.Tendsto.const_mul hD (Or.inr ENNReal.coe_ne_top)).congr' hcongr)
end Formalism.MainNotions.S.Gauge
