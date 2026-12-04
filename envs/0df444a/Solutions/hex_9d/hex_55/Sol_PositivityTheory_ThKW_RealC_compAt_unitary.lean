-- Prove2me | solution 1 for PositivityTheory.ThKW.RealC.compAt_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:00:10.686199+00:00
-- url     : https://prove2.me/submissions/500f7de0-ece1-4e4d-946d-fddc6c7990be

import Mathlib
import Definitions.hex_ee.hex_49.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_ImportsBis
import Definitions.hex_0c.hex_d5.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_ContinuousTheta
import Theorems.hex_3f.hex_01.Thm_PositivityTheory_ThKW_RealC_theta_inc
import Theorems.hex_77.hex_7b.Thm_PositivityTheory_ThKW_RealC_theta_conj
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix BoundedContinuousFunction ContDiff
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF MeasureTheory Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.RealWeil GlobalTheory.RealWeilF
open Classical
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.RealC
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace PositivityTheory.ThKW.RealC
theorem _root_.solution {σ : E →ₐ[F] E} {tau : InfinitePlace F → (E →+* ℂ)} (hτ : ∀ w x, tau w (σ x) = star (tau w x))
    {θ : InfinitePlace F → (Ainf F ⊗[F] E →+* ℂ)} (hθ : IsInfFamF tau θ) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
    (g : GAF σ J) (w : InfinitePlace F) :
    (compAtF θ w (mtF σ J g))ᴴ * J.map (tau w) * compAtF θ w (mtF σ J g) = J.map (tau w) := by
  have hg : Formalism.UG.cT (cAF σ) (mtF σ J g) * J.map (incAF F E) * mtF σ J g = J.map (incAF F E) := g.2
  have h1 := congrArg (compAtF θ w) hg
  have h2 : compAtF θ w (J.map (incAF F E)) = J.map (tau w) := by
    ext i j
    exact theta_inc (hθ w) _
  have h3 : compAtF θ w (Formalism.UG.cT (cAF σ) (mtF σ J g)) = (compAtF θ w (mtF σ J g))ᴴ := by
    ext i j
    exact theta_conj (hτ w) (hθ w) _
  rw [← h2, ← h3]
  refine Eq.trans ?_ h1
  unfold compAtF
  rw [Matrix.map_mul, Matrix.map_mul]
end PositivityTheory.ThKW.RealC
