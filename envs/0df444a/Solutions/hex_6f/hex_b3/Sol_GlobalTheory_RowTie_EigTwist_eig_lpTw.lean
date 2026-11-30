-- Prove2me | solution 1 for GlobalTheory.RowTie.EigTwist.eig_lpTw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:56:20.922756+00:00
-- url     : https://prove2.me/submissions/e1743f19-664c-4e32-826a-53fc33c67841

import Mathlib
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_54.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightRegularOfExt
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RootsCharpolySmulMatrix
import Theorems.hex_bb.hex_8a.Thm_GlobalTheory_RowTie_EigTwist_roots_charpoly_smul
import Theorems.hex_d1.hex_4e.Thm_GlobalTheory_WeilDeligne_WD_ind


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory.WeilDeligne
open scoped TensorProduct
open GlobalTheory GlobalTheory.RowTie GlobalTheory.RowTie.EigTwist
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {B : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver B w}
namespace GlobalTheory.RowTie.EigTwist
theorem _root_.solution (x : WD h) {φ : Weil h} (hφ : deg φ = 1) (s : ℝ) :
    (x.lpTw s).eig φ = (x.eig φ).map (· * ((normV w : ℕ) : ℂ) ^ ((s : ℝ) : ℂ)) := by
  induction x using WD.ind with
  | hP n a =>
    rw [WD.lpTw_mk, WD.eig_mk, WD.eig_mk, WDRep.tw_ρ, hφ, zpow_one, roots_charpoly_smul]
end GlobalTheory.RowTie.EigTwist
