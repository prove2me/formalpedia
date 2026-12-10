-- Prove2me | solution 1 for GlobalTheory.PtExt.GlueSec.span_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T11:49:01.215653+00:00
-- url     : https://prove2.me/submissions/3f6446af-0647-467e-beac-afc03cd54bea

import Mathlib
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
import Definitions.hex_55.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatFamilyExistsUnique
import Definitions.hex_10.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointwiseCocycleLocalSectionsGlueBasicOpenCover
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct WithConv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB RigLB CubicalStr Theta thφ thε thK x3)
open GlobalTheory GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PDiv GlobalTheory.PtExt
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PtExt GlobalTheory.PtExt.GlueSec
variable {R : Type} [CommRing R] {X : Over (Sp R)} {K : Type} {W : K → X.left.Opens} {u : Fn1 X}
  {D : Type} [CommRing D] [Algebra R D] (x : Pt X D) {n : ℕ}
  (τ : Fin n → ∀ (E : Type) [CommRing E] [Algebra R E], (D →ₐ[R] E) → E)
variable {x τ} {s : Fin n → D}
namespace GlobalTheory.PtExt.GlueSec
theorem _root_.solution (hs : Ideal.span (Set.range s) = ⊤) {E : Type} [CommRing E] [Algebra R E]
    (ψ : D →ₐ[R] E) : Ideal.span (Set.range fun a ↦ ψ (s a)) = ⊤ := by
  have : (Set.range fun a ↦ ψ (s a)) = ψ '' Set.range s := (Set.range_comp ψ s)
  rw [this, ← Ideal.map_span, hs, Ideal.map_top]
end GlobalTheory.PtExt.GlueSec
