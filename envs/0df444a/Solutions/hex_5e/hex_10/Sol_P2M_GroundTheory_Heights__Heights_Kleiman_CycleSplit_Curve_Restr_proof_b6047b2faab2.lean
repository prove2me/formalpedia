-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_Curve_Restr_proof_b6047b2faab2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:48:51.204516+00:00
-- url     : https://prove2.me/submissions/235e9e25-853e-4ea3-9d57-e48ae80b2cf3

import Mathlib
import Definitions.hex_ae.hex_53.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CycleSplitCurveRestrSt
import Definitions.hex_ae.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PPrimeFiltrationPoint
import Definitions.hex_91.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsMemSupport
import Definitions.hex_70.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PCycleSplitCurveRestr
import Theorems.hex_c5.hex_59.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_Curve_Restr_restrLen_primeOf_253bf47c9fa7
import Theorems.hex_e4.hex_80.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_CechZerothCohomologySections_proof_666dbd5f83b0
import Theorems.hex_a5.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_PrimeFiltration_Irrelevant_proof_a0f9d6421b8f
import Theorems.hex_e7.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_PrimeFiltration_Point_proof_d22f31b4a055


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial Filter
noncomputable section
universe u w
open CycleSplit.Curve.Restr
namespace GroundTheory.Heights₂.Heights.Kleiman
namespace CycleSplit.Curve.Restr
theorem _root_.solution (hSC : SurjectiveClosed.Statement.{u, w})
    (hRQ : PrimeFiltration.RestrictQuot.Statement.{u, w}) : CycleSplit.Curve.Restr.Statement.{u, w} := by
  intro S _ _ Ω _ _ N x pp hpp hhom hle j hj hX K' _ _ ψ hker hxy Q Q' r hRD
  have hpy : primeOf (S := S) (fun i => ψ (ratio hj i)) = pp :=
    (PrimeFiltration.Point.proof S Ω N x pp hpp hhom hle j hj hX).2 K' ψ hker
  have hyj : ψ (ratio hj j) ≠ 0 := by
    have : ratio (S := S) hj j = 1 := Subtype.ext (div_self hj)
    rw [this, map_one]
    exact one_ne_zero
  have hy0 : (fun i => ψ (ratio hj i)) ≠ 0 := fun h0 => hyj (congrFun h0 j)
  obtain ⟨c₀, hc₀⟩ := hSC S Ω N x Q pp hhom
  filter_upwards [eventually_ge_atTop c₀.toNat] with c hc
  have hcc : c₀ ≤ (c : ℤ) := by omega
  obtain ⟨E1⟩ := hRQ S Ω N x pp hpp hhom hle j hj hX K' ψ hker hxy Q Q' r hRD c 0
  obtain ⟨E2⟩ := CechZerothCohomologySections.proof S K' N _ K'
    (Q'.toSubSystem.twist (twistSys S (fun l => ψ (ratio hj l)) c)) hy0
  have E0 := quotEquiv (Q.toSubSystem.twist (twistSys S x c))
    ((Q.toSubSystem.twist (twistSys S x c)).twist (idealSys x pp)) (hc₀ c hcc)
  conv_rhs => rw [← hpy]
  rw [restrLen_primeOf _ hyj]
  unfold restrLen
  rw [(E0.trans (E1.trans E2)).length_eq]
end CycleSplit.Curve.Restr
end GroundTheory.Heights₂.Heights.Kleiman
