-- Prove2me | solution 1 for GlobalTheory.TwInputs.EigModel.not_eigOcc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:22:26.327475+00:00
-- url     : https://prove2.me/submissions/ff3b9327-fe7f-4469-8336-a11dc2a4e54d

import Mathlib
import Definitions.hex_86.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoFormsOff
import Definitions.hex_75.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivSupOfIsotypicPartsInternalDirectSum
import Definitions.hex_f9.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsTripleForOfOff
import Definitions.hex_49.hex_98.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MeetsReferenceOfMeetsAll

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwInputs GlobalTheory.TwInputs.EigModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.IntegralHeckeForms Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2 Formalism.L2.Host Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
open GlobalTheory.Triple (heckeVal satake muBase)
variable {D : D7}
variable {cf : CharFrame D} {Rw : RowSide D} {Sb : Finset (PlE D.host)} {eig : ℕ → D.what₂.FT → ℕ → PlE D.host → ↥D.LL0}
namespace GlobalTheory.TwInputs.EigModel
theorem _root_.solution (S : RatDat D.ntw) (θ) (hL) {j} (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) {σ} (ho : D.what₂.isot j σ ≠ ⊥)
    (hg : D.nd.goodRow σ) (hb : goodL D S θ j = ⊥) : ¬ EigOcc D S θ hL Sb eig := fun h =>
  let ⟨x, hx, h0, _⟩ := h j h1 h2 σ ho hg
  h0 (by rwa [hb, Submodule.mem_bot] at hx)
end GlobalTheory.TwInputs.EigModel
