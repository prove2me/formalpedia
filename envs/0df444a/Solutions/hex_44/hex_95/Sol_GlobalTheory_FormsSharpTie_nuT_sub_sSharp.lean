-- Prove2me | solution 1 for GlobalTheory.FormsSharpTie.nuT_sub_sSharp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T21:01:47.648503+00:00
-- url     : https://prove2.me/submissions/62c7c376-7f66-4c04-a24b-7b6e9d92630b

import Mathlib
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaDistributionUnfolded
import Definitions.hex_31.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsMidLevIff
import Definitions.hex_a6.hex_14.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SharpPoly
import Definitions.hex_01.hex_c5.Def_Formalism_LocalToGlobal_InertKernelTheory_K2OfAgreements
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
import Definitions.hex_c8.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FormsSharpAtOfValTied
import Theorems.hex_7a.hex_66.Thm_GlobalTheory_FormsSharpTie_sharpWt_rat
import Theorems.hex_ba.hex_f1.Thm_Formalism_BasicNotions_DGamMink_chTw


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FormsSharpTie
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Forms Formalism.L2.KerInert.K2
namespace GlobalTheory.FormsSharpTie
theorem _root_.solution (D : D7) (Tw : TwForms D) (u : D.what₂.Word) (μ : D.what₂.Tup) (j : ℕ) (hj : j < D.R.m)
    (τ : D.what₂.Tau) (r : Fin (D.R.N j)) :
    (nuT D u j τ r : ℤ) - (D.chTw u μ).sSharp j τ = (lamTG (Tw.fm u μ) j τ).w r := by
  have h := sharpWt_rat D Tw u μ j hj τ r
  set z : ℤ := (nuT D u j τ r : ℤ) - (D.chTw u μ).sSharp j τ with hz
  set w : ℤ := ((Tw.fm u μ).lam j τ).w r with hw
  show z = ((Tw.fm u μ).lam j τ).w r - ((j * (D.R.t + 1) / 2 : ℕ) : ℤ)
  rw [← hw]
  generalize hn : j * (D.R.t + 1) = n
  have h2 : (2 * (w - z) : ℚ) = (n : ℚ) := by
    rw [← hn]; push_cast; rw [h]; ring
  have h3 : 2 * (w - z) = (n : ℤ) := by exact_mod_cast h2
  omega
end GlobalTheory.FormsSharpTie
