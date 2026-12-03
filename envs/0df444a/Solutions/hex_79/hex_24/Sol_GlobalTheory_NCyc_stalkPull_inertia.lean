-- Prove2me | solution 1 for GlobalTheory.NCyc.stalkPull_inertia
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T23:32:41.18104+00:00
-- url     : https://prove2.me/submissions/511a96be-c623-499c-b58b-8b8a4673247a

import Mathlib
import Definitions.hex_d9.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMatrixForm
import Definitions.hex_60.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ProjectiveSpaceOverSpec
import Definitions.hex_4c.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsSepClosedResidueFieldPowerSeriesComplex
import Theorems.hex_19.hex_e3.Thm_GlobalTheory_NCyc_gfibPull_rep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open GlobalTheory GlobalTheory.NCyc
variable (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
variable {O : Type} [CommRing O] [HenselianLocalRing O] [IsSepClosed (ResidueField O)] (K : Type) [Field K] [Algebra O K]
variable [IsAlgClosed K] [FaithfulSMul O K] [Algebra.IsAlgebraic O K]
variable {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of O))
variable {p} {Y : Scheme.{0}} {q : Y ⟶ Spec (CommRingCat.of O)}
namespace GlobalTheory.NCyc
theorem _root_.solution (f : X ⟶ Y) (hf : f ≫ q = p) {x : SpecialPoint p} {y : SpecialPoint q}
    (L : StrictLoc X x.1) (M : StrictLoc Y y.1) (h : L.scheme ⟶ M.scheme) (hh : h ≫ M.toX = L.toX ≫ f) (n : ℕ)
    (σ : K ≃ₐ[O] K) :
    (stalkPull R K f hf L M h hh n).comp (inertia R K q n y M σ) =
      (inertia R K p n x L σ).comp (stalkPull R K f hf L M h hh n) :=
  gfibPull_rep R K h _ n σ
end GlobalTheory.NCyc
