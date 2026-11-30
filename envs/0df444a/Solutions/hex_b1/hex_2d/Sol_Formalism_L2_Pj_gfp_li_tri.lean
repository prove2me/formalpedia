-- Prove2me | solution 1 for Formalism.L2.Pj.gfp_li_tri
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:32:08.300105+00:00
-- url     : https://prove2.me/submissions/0010d9b0-f75a-4f86-b8ef-1cc0ff7b032e

import Definitions.hex_2f.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsGenFrGenFr
import Definitions.hex_54.hex_ac.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenFrPfB
import Definitions.hex_d8.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenFrPfS
import Definitions.hex_17.hex_20.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenFrPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Chart (JetR tvec tmap eigLat IsUnivChart)
namespace Formalism.L2.Pj
theorem _root_.solution {K : Type} [Field K] {m n : ℕ} (M : Fin m → Fin m → K) (hdiag : ∀ i, M i i = 1)
    (hlow : ∀ i j, j < i → M i j = 0) (e : Fin m → Fin n → K) (he : LinearIndependent K e) :
    LinearIndependent K (fun i => ∑ j, M i j • e j) := by
  classical
  rw [Fintype.linearIndependent_iff] at he ⊢
  intro g hg
  have hM : (Matrix.of M).det = 1 := by
    rw [Matrix.det_of_upperTriangular (by intro i j h; exact hlow i j h)]
    simp [hdiag]
  have hv : Matrix.vecMul g (Matrix.of M) = 0 := by
    have h0 : ∑ j, (Matrix.vecMul g (Matrix.of M) j) • e j = 0 := by
      rw [← hg]
      simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
      exact Finset.sum_comm
    funext j
    exact he _ h0 j
  intro i
  exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero (by rw [hM]; exact one_ne_zero) hv) i
end Formalism.L2.Pj
