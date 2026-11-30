-- Prove2me | solution 1 for Formalism.L2.Geo.chern_record
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:56:57.420428+00:00
-- url     : https://prove2.me/submissions/0caa5b8a-6959-412d-9861-acde7e7cd10a

import Definitions.hex_25.hex_25.Def_Formalism_LocalToGlobal_LatticeGeometry_CompNe
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_5b.hex_a3.Def_Formalism_SharpRestriction_Divisibility_PlaceRankTwoOne
import Definitions.hex_a4.hex_54.Def_Formalism_LocalToGlobal_LatticeGeometry_ShimuraSheafOfIndefiniteSubspace
import Theorems.hex_28.hex_4f.Thm_Formalism_L2_Geo_chern_linRoot_pow
import Theorems.hex_eb.hex_0b.Thm_Formalism_L2_Geo_inter_congr
import Theorems.hex_90.hex_0c.Thm_Formalism_L2_Geo_datW_N


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.Geo
variable {D : D7} {G : DV.Geo D.what₂.LL} {Lev : Type} {jC : ∀ (p : ℕ) [Fact p.Prime], PlL D p → (DV.KW p →+* ℂ)}
  {ng : NgPkg}
namespace Formalism.L2.Geo
theorem _root_.solution (X : DivX D) (κg : X.Lev) (U : ∀ w : Dat D X.Lev, ShimU D X.geo jC ng w)
    (eC : ∀ j, 1 ≤ j → j ≤ D.R.m → X.Comp j ≃ (U (datW D κg j)).Comp) (hG : CompatibleGeometry X κg U eC) {j : ℕ} (h1 : 1 ≤ j)
    (h2 : j ≤ D.R.m) (hM : MumfordU (U (datW D κg j))) (la : D.what₂.Tau → Fin D.R.r → ℤ) :
    (U (datW D κg j)).cx.chern (Formalism.DegreeFormula.linRoot (fun τ i => ((la τ (Fin.cast (datW_N D κg j) i) : ℤ) : ℝ)) ^
        Formalism.DegreeFormula.dimFl D.what₂.Tau (datW D κg j).N) =
      ∑ c, ((X.geo.inter (X.Yv j c) (fun _ => X.Lw j c la) : ℤ) : ℝ) := by
  rw [chern_linRoot_pow (U (datW D κg j)) hM (fun τ i => la τ (Fin.cast (datW_N D κg j) i))]
  symm
  refine Fintype.sum_equiv (eC j h1 h2) _ _ (fun c => ?_)
  exact congrArg (fun n : ℤ => (n : ℝ)) (inter_congr X.geo (hG.yv j h1 h2 c) _ _ (hG.lw j h1 h2 c la))
end Formalism.L2.Geo
