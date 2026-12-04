-- Prove2me | solution 1 for GlobalTheory.ToricRational.isValueTied_of_isToricElt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:03:17.868236+00:00
-- url     : https://prove2.me/submissions/59c61d44-9d04-415c-9605-22ad1b309a63

import Mathlib
import Definitions.hex_6f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValApplySubLtOne
import Definitions.hex_d3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertialOrderFifteenCharAuxiliaryPrimeSpec
import Definitions.hex_ab.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsValueTiedOfIsToricElt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions GlobalTheory.CMVal GlobalTheory.HeckeGal GlobalTheory.ToricDenom
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport (lamF upIdele)
open GlobalTheory GlobalTheory.ToricRational
attribute [local instance 10000] GlobalTheory.GalChar.isTorsionFree_field
variable {D : D7} {N : NData D.R D.host D.what₂} (X : NTw D.R D.host D.what₂ D.LL0 N)
variable {X}
namespace GlobalTheory.ToricRational
theorem _root_.solution (h : IsToricElt X) : IsValueTied X := fun i hi =>
  let ⟨ι, h1, h2⟩ := h i hi
  ⟨ι, h1, fun lam s hs =>
    let ⟨I, j, φ, κ, 𝔣, χ, _, a, b, c, _⟩ := h2 lam s hs
    ⟨I, j, φ, κ, 𝔣, χ, a, b, c⟩⟩
end GlobalTheory.ToricRational
