-- Prove2me | solution 1 for GlobalTheory.ZJ.GenericTorus.exists_kerIs_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:05:32.698845+00:00
-- url     : https://prove2.me/submissions/e4a53a28-9f4a-4356-aa4d-261037036baa

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_c5.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfTorusBased
import Definitions.hex_fd.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsIsoGenericOfDenseFibres
import Definitions.hex_f9.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PullPullAndSplitPull
import Definitions.hex_1b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusCutByInvariantRatiosField
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_b8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSplitTorusKernelGenericFibre
import Theorems.hex_14.hex_a1.Thm_GlobalTheory_ZJ_GenericTorus_GraphRep_isIso
import Theorems.hex_d1.hex_45.Thm_GlobalTheory_ZJ_GenericTorus_GraphRep_kerIs
import Theorems.hex_5f.hex_1e.Thm_GlobalTheory_ZJ_GenericTorus_based_pull
import Theorems.hex_66.hex_07.Thm_GlobalTheory_ZJ_GenericTorus_exists_graphRep
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_27.hex_84.Thm_GlobalTheory_ZJ_Charts_kerIs_of_torus
import Theorems.hex_39.hex_10.Thm_GlobalTheory_isIso_generic_of_dense_fibres
import Theorems.hex_03.hex_76.Thm_GlobalTheory_splitTorus_properties


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
noncomputable section
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.GenericTorus
open GlobalTheory.ZJ.SplitPull
namespace GlobalTheory.ZJ.GenericTorus
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G] [Smooth G.hom] [IsSeparated G.hom] [QuasiCompact G.hom] (C : Charts G.left) (d : ℕ) (c : Fin d → C.Cl) (Sg : Set (Sp R)) [IsAffineHom (pullback.fst G.hom (Out.jK R))], Dense Sg → C.SplitOn c Sg → ∀ (a) (j : Fin d → C.I), C.Based c a j → ∃ i : splitTorus (Sp (FractionRing R)) (Fin d → ℤ) ⟶ ((Over.pullback (Out.jK R)).obj G), Charts.KerIs (H := ((Over.pullback (Out.jK R)).obj G)) (C.pull (pullback.fst G.hom (Out.jK R))) a j i := by
  intro R _ _ _ G _ _ _ _ _ C d c Sg _ hD hS a j hb
  obtain ⟨K₀, K₁, _, _, _, _, κ, p, u, hr⟩ := exists_graphRep C a j hb.1
  have fT : LocallyOfFinitePresentation (splitTorus (Sp R) (Fin d → ℤ)).hom :=
    ((splitTorus_properties (Sp R)).1 (Fin d → ℤ)).2.1
  have fib : ∀ x ∈ Sg, ∃ (K : Type) (_ : Field K) (t : Sp K ⟶ Sp R), Set.range t = {x} ∧
      IsIso ((Over.pullback t).map p) ∧ IsIso ((Over.pullback t).map u) := by
    intro x hx
    obtain ⟨K, _, t, _, ht, hc, i, hi⟩ := hS x hx
    obtain ⟨e, hr'⟩ := hr.pull t
    have : Smooth ((Over.pullback t).obj G).hom := inferInstanceAs (Smooth (pullback.snd _ _))
    have : IsSeparated ((Over.pullback t).obj G).hom := inferInstanceAs (IsSeparated (pullback.snd _ _))
    have : QuasiCompact ((Over.pullback t).obj G).hom := inferInstanceAs (QuasiCompact (pullback.snd _ _))
    have hk := GlobalTheory.ZJ.Charts.kerIs_of_torus K ((Over.pullback t).obj G) (C.pull (pullback.fst G.hom t)) d c i a j hc hi
      (based_pull t hb)
    obtain ⟨h₁, h₂⟩ := GraphRep.isIso (based_pull t hb) hr' hk
    exact ⟨K, inferInstance, t, ht, h₁, IsIso.of_isIso_comp_right _ e.inv⟩
  have hp := isIso_generic_of_dense_fibres R K₁ K₀ p Sg hD fun x hx => by
    obtain ⟨K, _, t, ht, h, -⟩ := fib x hx
    exact ⟨K, inferInstance, t, ht, h⟩
  have hu := isIso_generic_of_dense_fibres R K₁ _ u Sg hD fun x hx => by
    obtain ⟨K, _, t, ht, -, h⟩ := fib x hx
    exact ⟨K, inferInstance, t, ht, h⟩
  obtain ⟨e, hr'⟩ := hr.pull (Out.jK R)
  exact ⟨_, hr'.kerIs⟩
end GlobalTheory.ZJ.GenericTorus
