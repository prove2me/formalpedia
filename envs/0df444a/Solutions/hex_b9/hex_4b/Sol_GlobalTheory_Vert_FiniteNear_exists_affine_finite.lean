-- Prove2me | solution 1 for GlobalTheory.Vert.FiniteNear.exists_affine_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-17T22:34:40.971403+00:00
-- url     : https://prove2.me/submissions/325a23cc-ddb7-485f-aad8-76c83fc08ebd

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_97.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAlgebraicOfFiniteTypeOfComapEqBot
import Definitions.hex_dd.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightLeHeightComapFiniteTypeStatement
import Definitions.hex_16.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineFiniteCoverRelDimZero
import Theorems.hex_f7.hex_d4.Thm_GlobalTheory_Vert_FiniteNear_finite_app_of_le
import Theorems.hex_f7.hex_4b.Thm_GlobalTheory_Vert_FiniteNear_finite_preimage
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.Twist
open TopologicalSpace
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Vert GlobalTheory.Vert.FiniteNear
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B B' : Model O}
namespace GlobalTheory.Vert.FiniteNear
theorem _root_.solution (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (B B' : GlobalTheory.Vert.Model O) (f : GlobalTheory.Vert.Model.Hom B' B) (hf : f.relDim = 0) (y : B.X)
    (hy : ringKrullDim (B.X.presheaf.stalk y) ≤ 1) :
    ∃ V : B.X.Opens, y ∈ V ∧ IsAffineOpen V ∧ IsAffineOpen (f.f ⁻¹ᵁ V) ∧
      (letI := (f.f.app V).hom.toAlgebra; Module.Finite Γ(B.X, V) Γ(B'.X, f.f ⁻¹ᵁ V)) := by
  obtain ⟨V₀, hV₀, hfin⟩ := exists_isFinite_morphismRestrict_of_finite_preimage_singleton f.f y
    (finite_preimage f hf hy)
  obtain ⟨V, hV, hyV, hle⟩ := Opens.isBasis_iff_nbhd.1 B.X.isBasis_affineOpens hV₀
  replace hV : IsAffineOpen V := hV
  obtain ⟨hW, hF⟩ := finite_app_of_le f.f hV hle
  exact ⟨V, hyV, hV, hW, hF⟩
end GlobalTheory.Vert.FiniteNear
