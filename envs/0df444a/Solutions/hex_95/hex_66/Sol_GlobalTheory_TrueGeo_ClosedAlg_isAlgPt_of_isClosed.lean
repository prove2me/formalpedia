-- Prove2me | solution 1 for GlobalTheory.TrueGeo.ClosedAlg.isAlgPt_of_isClosed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T18:52:31.432454+00:00
-- url     : https://prove2.me/submissions/f53e5ee9-c570-47fb-99b8-8802d58b057d

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_33.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosedPointGeometricFibresFinite
import Definitions.hex_28.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqOfSpecializesOfFinite
import Definitions.hex_73.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosedPointAlgebraic
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_a7.hex_39.Thm_GlobalTheory_Mean4O_GeomPt_isAlgPt
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_f5.hex_e6.Thm_GlobalTheory_TrueGeo_ExtConj_closed_point_geometric_fibres_finite
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.ClosedAlg
namespace GlobalTheory.TrueGeo.ClosedAlg
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (M : TrueGeo.Model Y) (x : Y.X), IsClosed ({x} : Set Y.X) → ArInt.IsAlgPt (M.j x) := by
  intro F _ _ Y M x hx
  let ι : F →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  letI : Algebra F (AlgebraicClosure ℚ) := ι.toRingHom.toAlgebra
  obtain ⟨⟨⟨y, hy⟩, hyx⟩⟩ := (ExtConj.closed_point_geometric_fibres_finite (K := AlgebraicClosure ℚ) Y.str x hx).1
  have h : (y ≫ M.j) ≫ M.p = spMap ((algebraMap F (AlgebraicClosure ℚ)).comp (algebraMap (𝓞 F) F)) := by
    rw [Category.assoc, M.pb.w, ← Category.assoc, hy]
    exact (Spec.map_comp _ _).symm
  have h2 := GlobalTheory.Mean4O.GeomPt.isAlgPt M.ar
    (⟨y ≫ M.j, h⟩ : GlobalTheory.Mean4O.GeomPt M.p ((algebraMap F (AlgebraicClosure ℚ)).comp (algebraMap (𝓞 F) F)))
  subst hyx
  exact h2
end GlobalTheory.TrueGeo.ClosedAlg
