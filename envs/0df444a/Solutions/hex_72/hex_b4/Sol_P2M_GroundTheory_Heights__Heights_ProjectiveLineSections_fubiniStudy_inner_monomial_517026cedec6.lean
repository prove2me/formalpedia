-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ProjectiveLineSections_fubiniStudy_inner_monomial_517026cedec6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T02:33:21.861591+00:00
-- url     : https://prove2.me/submissions/ee2acff4-ff74-46b0-859d-ad4f17b4d724

import Mathlib
import Definitions.hex_82.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization
import Definitions.hex_ed.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeExact
import Definitions.hex_b1.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_MonomialBases_ProjectiveLineSections

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open AlgebraicGeometry NumberField TensorProduct GroundTheory.Arith.SchemeCoh Matrix
open ProjScheme SectionsLatticeFS
noncomputable section
open GroundTheory.Heights₂.Heights.ProjectiveLineSections
variable (hfin : SectionsLattice.Finite.Statement) (hl2 : SectionsLattice.L2.Statement)
  (hflat : PNFlat.Statement.{0}) (hred : PNReduced.Statement.{0})
  (hf : FSContinuousFrame.Statement.{0}) (hc : FSNormConj.Statement.{0})
  (hs : FSFullSupport.Statement) (hci : FSConjInvariant.Statement)
namespace GroundTheory.Heights₂.Heights.ProjectiveLineSections
theorem _root_.solution (hm : L2MonomialOrthogonality.Statement) (n : ℕ) (σ : ℚ →+* ℂ) (a b : Fin 2 →₀ ℕ)
    (ha : a.degree = n) (hb : b.degree = n) :
    fubiniStudyL2Inner ℚ n (CP.fsMeasure 1) σ
        ((1 : ComplexAt σ) ⊗ₜ[𝓞 ℚ] polySection (monomial_mem_grading (A := 𝓞 ℚ) a ha))
        ((1 : ComplexAt σ) ⊗ₜ[𝓞 ℚ] polySection (monomial_mem_grading (A := 𝓞 ℚ) b hb)) =
      if a = b then
        (((∏ i, ((a i).factorial : ℝ)) * (Nat.factorial 1) / (n + 1).factorial : ℝ) : ℂ)
      else 0 := by
  subst ha
  exact hm ℚ 1 σ a b hb
end GroundTheory.Heights₂.Heights.ProjectiveLineSections
