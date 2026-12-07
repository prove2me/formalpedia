-- Prove2me | solution 1 for GlobalTheory.UseLoc.InstPoly.chiT_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:41:10.687659+00:00
-- url     : https://prove2.me/submissions/25d04685-2a30-40bd-b704-c0ad29bc156e

import Mathlib
import Definitions.hex_ab.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftQMk
import Definitions.hex_af.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ScaleRootsProdIcc
import Theorems.hex_e6.hex_68.Thm_GlobalTheory_UseLoc_InstPoly_chiOC_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pass GlobalTheory.Cut GlobalTheory.UseLoc Module Classical
noncomputable section
open GlobalTheory GlobalTheory.UseLoc GlobalTheory.UseLoc.InstPoly
open Polynomial
variable {D : D7} {i : D.nd.Loc} {w : HeightOneSpectrum (𝓞 D.host.E)} {hw : w ∈ placesOver D.host.E (D.nd.l i)}
set_option maxHeartbeats 1000000
namespace GlobalTheory.UseLoc.InstPoly
theorem _root_.solution (C : TruncatedSeriesCountingIdentities.CoefExt D i w hw) (θ : Br.G D.nbr i w hw →* (↥(OL C.LL))ˣ) (c : ℕ)
    (g : Br.G D.nbr i w hw) :
    ((chiT C θ c g : (↥(OL C.LL))ˣ) : ↥(OL C.LL)) =
      (((θ g : (↥(OL C.LL))ˣ) : ↥(OL C.LL)) *
        phiC C ((((chiU D.nd i 1)⁻¹ (decS D.nd w (Br.iota D.nbr i w hw g))) : (D.nd.O i)ˣ) : D.nd.O i)) *
      phiC C ((chiU D.nd i c (decS D.nd w (Br.iota D.nbr i w hw g)) : (D.nd.O i)ˣ) : D.nd.O i) := by
  have e : ((chiT C θ c g : (↥(OL C.LL))ˣ) : ↥(OL C.LL)) =
      ((chiOC C (chiU D.nd i c * (chiU D.nd i 1)⁻¹) g : (↥(OL C.LL))ˣ) : ↥(OL C.LL)) *
        ((θ g : (↥(OL C.LL))ˣ) : ↥(OL C.LL)) := rfl
  have e2 : ((((chiU D.nd i c * (chiU D.nd i 1)⁻¹) (decS D.nd w (Br.iota D.nbr i w hw g))) : (D.nd.O i)ˣ) : D.nd.O i)
      = ((chiU D.nd i c (decS D.nd w (Br.iota D.nbr i w hw g)) : (D.nd.O i)ˣ) : D.nd.O i) *
        ((((chiU D.nd i 1)⁻¹ (decS D.nd w (Br.iota D.nbr i w hw g))) : (D.nd.O i)ˣ) : D.nd.O i) := rfl
  rw [e, chiOC_val C (chiU D.nd i c * (chiU D.nd i 1)⁻¹) g, e2, map_mul]
  ring
end GlobalTheory.UseLoc.InstPoly
