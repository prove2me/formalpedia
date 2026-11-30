-- Prove2me | solution 1 for GlobalTheory.Et.H0.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:03:24.494668+00:00
-- url     : https://prove2.me/submissions/79ca1240-c220-4281-b5ad-49d8f42a57a1

import Mathlib
import Definitions.hex_d9.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMatrixForm
import Definitions.hex_bc.hex_df.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_YonedaAddNaturalityLeft
import Theorems.hex_b1.hex_be.Thm_GlobalTheory_Et_H0_e_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.Et
open GlobalTheory GlobalTheory.Et GlobalTheory.Et.H0
variable (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
namespace GlobalTheory.Et.H0
theorem _root_.solution :
    Presheaf.IsSheaf Scheme.proetaleTopology.{0} (coefPre R) ∧
      ∃ e : ∀ X : Scheme.{0}, H R 0 X ≃ₗ[R] C(X, R),
        ∀ {X Y : Scheme.{0}} (f : X ⟶ Y) (x : H R 0 Y), e X (pull R 0 f x) = (e Y x).comp f.base.hom :=
  ⟨sh R, e R, fun f x => e_pull R f x⟩
end GlobalTheory.Et.H0
