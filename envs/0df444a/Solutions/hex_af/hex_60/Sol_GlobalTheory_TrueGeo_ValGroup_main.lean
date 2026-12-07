-- Prove2me | solution 1 for GlobalTheory.TrueGeo.ValGroup.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T19:02:44.265888+00:00
-- url     : https://prove2.me/submissions/49a3deb7-d410-4006-85d5-eb764eccac1d

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_33.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosedPointGeometricFibresFinite
import Definitions.hex_fd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuativeExtensionPoint
import Definitions.hex_f3.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricDifferenceLog
import Theorems.hex_4b.hex_f7.Thm_GlobalTheory_TrueGeo_ValGroup_exists_log_sub
import Theorems.hex_e1.hex_6f.Thm_GlobalTheory_TrueGeo_ValGroup_nonempty_algPt
import Theorems.hex_92.hex_e3.Thm_GlobalTheory_AnalyticLineDerivative_main
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_35.hex_15.Thm_GlobalTheory_TrueGeo_ExtConj_main
import Theorems.hex_23.hex_8e.Thm_GlobalTheory_TrueGeo_exists_valuationRing_point
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.ValGroup
namespace GlobalTheory.TrueGeo.ValGroup
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (C : CxSt F) (Y : Var F) (A : Adl C Y) (M : TrueGeo.Model Y) (L L' : HermLB M.p) (k : ℕ+) (cf cf' : HeightOneSpectrum (𝓞 F) → ℝ), A.Induced M L k cf → A.Induced M L' k cf' → ∀ v : HeightOneSpectrum (𝓞 F), ∃ (e : Ext v) (α : AlgebraicClosure F), α ≠ 0 ∧ ((k : ℕ) : ℝ) * (A.n : ℕ) * (cf' v - cf v) = Real.log (e.w α) := by
  intro F _ _ C Y A M L L' k cf cf' ⟨_, r, _, _, h⟩ ⟨_, r', _, _, h'⟩ v
  obtain ⟨e⟩ := (ExtConj.main F).1 v
  obtain ⟨y⟩ := nonempty_algPt Y
  obtain ⟨yt, hyt, hU⟩ := exists_valuationRing_point F Y M v e y
  have chart (B : HermLB M.p) : ∃ i, yt (IsLocalRing.closedPoint e.O) ∈ B.B.U i :=
    Opens.mem_iSup.1 (B.isLB.cover.ge (Set.mem_univ _))
  obtain ⟨i, hi⟩ := chart L
  obtain ⟨i', hi'⟩ := chart L'
  have h₁ := h v e y yt (fun _ => i) hyt (hU _ hi).1
  have h₂ := h' v e y yt (fun _ => i') hyt (hU _ hi').1
  obtain ⟨a, ha, h₃⟩ := exists_log_sub e.w
    (valAt y.1 (((eqn A.D (below y.1))⁻¹ ^ (k : ℕ) * r (fun _ => i) : Y.Fnˣ) : Y.Fn))
    (valAt y.1 (((eqn A.D (below y.1))⁻¹ ^ (k : ℕ) * r' (fun _ => i') : Y.Fnˣ) : Y.Fn))
  refine ⟨e, a, ha, ?_⟩
  rw [← h₃]
  linarith
end GlobalTheory.TrueGeo.ValGroup
