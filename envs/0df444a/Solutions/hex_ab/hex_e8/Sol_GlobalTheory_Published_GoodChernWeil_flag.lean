-- Prove2me | solution 1 for GlobalTheory.Published.GoodChernWeil.flag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T17:07:46.226484+00:00
-- url     : https://prove2.me/submissions/850b4aff-21a0-43bc-b7a0-f09d97f6203c

import Mathlib
import Definitions.hex_95.hex_28.Def_Formalism_DegreeFormula_Statement
import Definitions.hex_95.hex_43.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FlagComponentFramedPointFrame
import Definitions.hex_12.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankRiemannRochNsmulHyperplane
import Definitions.hex_38.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FirstIndexEqOfUnfolded
import Definitions.hex_bd.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AntisymmFibrePointTwo_890ee619b0804a3d
import Definitions.hex_5a.hex_af.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordProportionality_1c657ce3df292e7e
import Theorems.hex_b7.hex_10.Thm_GlobalTheory_Ex_ArcF_charZero
import Theorems.hex_6e.hex_e3.Thm_GlobalTheory_Ex_Full_charZero
import Theorems.hex_3a.hex_5e.Thm_GlobalTheory_ZH_TestVal_charZero
import Theorems.hex_a8.hex_d2.Thm_GlobalTheory_ZH_WeightZeroUnit_charZero
import Theorems.hex_59.hex_4c.Thm_GlobalTheory_ZJ_Core_Test_charZero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Published
open AlgebraicGeometry CategoryTheory MvPolynomial GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric
namespace GlobalTheory.Published
namespace GoodChernWeil
theorem _root_.solution (h : GoodChernWeil) {F : Type} [Field F] {σ : F →+* ℂ} {X Y : Var F} {ι : Type} [Fintype ι]
    {m : ι → ℕ} {E : Fr (ratOf X) m 0} {E' : Fr (ratOf Y) m m} {φ : X.Fn →ₐ[F] Y.Fn} {f : Y.X ⟶ X.X} {gr : Root m → Y.Dv}
    (hf : Refines E E' φ f) (hg : IsGraded E' gr) {O : X.X.Opens} {H : Mat m X.Fn → CxPts X.str σ → Mat m ℂ}
    (hH : IsMetricOn E O H) (hG : IsGood E O H) {Q : MvPolynomial (Root m) ℝ} {R : MvPolynomial (ι × ℕ) ℝ}
    (hR : antisymm Q = chernRoots m R * rootDiscr m) : HasChernIntegral E O H R (Y.interPoly gr Q) := by
  have : CharZero F := σ.charZero
  rw [h.2 F X Y ι m E E' φ f gr hf hg Q R hR]
  exact h.1 F σ X Y ι m E E' φ f gr hf hg O H hH hG R
end GoodChernWeil
end GlobalTheory.Published
