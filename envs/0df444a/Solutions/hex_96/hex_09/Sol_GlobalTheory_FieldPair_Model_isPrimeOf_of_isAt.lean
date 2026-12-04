-- Prove2me | solution 1 for GlobalTheory.FieldPair.Model.isPrimeOf_of_isAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T13:48:50.485897+00:00
-- url     : https://prove2.me/submissions/8bcae254-c29b-4cf3-85d9-e45f0567b0d4

import Mathlib
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_89.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocModelLocRingAndExistsTrBasis
import Definitions.hex_a3.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsPlacePlane
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_bd.hex_05.Thm_GlobalTheory_Discrepancy_DivOver_IsAt_through
import Theorems.hex_e4.hex_ff.Thm_GlobalTheory_FieldPair_Dominates_trans
import Theorems.hex_03.hex_74.Thm_GlobalTheory_FieldPair_Place_IsFormOrd_ne_zero
import Theorems.hex_91.hex_14.Thm_GlobalTheory_FieldPair_Place_ord_eq_zero
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy
open GlobalTheory GlobalTheory.FieldPair GlobalTheory.FieldPair.Model
variable {k K : Type} [Field k] [Field K] {c : k →+* K} {n : ℕ}
variable {X : Scheme.{0}} [IsIntegral X] {p : X ⟶ Sp k}
namespace GlobalTheory.FieldPair.Model
theorem _root_.solution {E : DivOver p} {x z : X} (hE : E.IsAt z) (hz : z ⤳ x) :
    (placeEquiv p E).IsPrimeOf (locRing x) := by
  refine ⟨hE.through hz, fun f hf => ?_⟩
  obtain ⟨a, rfl⟩ := (hE f).1 hf
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  have hzU : z ∈ U := hz.mem_open U.isOpen hx
  letI := X.presheaf.algebra_section_stalk (⟨z, hzU⟩ : U)
  haveI := hU.isLocalization_stalk ⟨z, hzU⟩
  obtain ⟨⟨r, s⟩, e⟩ := IsLocalization.surj (hU.primeIdealOf ⟨z, hzU⟩).asIdeal.primeCompl
    (S := X.presheaf.stalk z) a
  have hs : IsUnit (X.presheaf.germ U z hzU s.1) :=
    IsLocalization.map_units (M := (hU.primeIdealOf ⟨z, hzU⟩).asIdeal.primeCompl)
      (X.presheaf.stalk z) s
  have hs' : IsUnit (hE.equiv (X.presheaf.germ U z hzU s.1)) := hs.map hE.equiv.toRingHom
  have ho : (placeEquiv p E).ord
      (algebraMap _ X.functionField (X.presheaf.germ U z hzU s.1)) = 0 :=
    Place.ord_eq_zero (placeEquiv p E) (u := hE.equiv (X.presheaf.germ U z hzU s.1)) hs'
  have h1 (r : Γ(X, U)) :
      algebraMap _ X.functionField (X.presheaf.germ U z hzU r) ∈ locRing x :=
    ⟨X.presheaf.germ U x hx r, (algebraMap_germ hx r).trans (algebraMap_germ hzU r).symm⟩
  have h2 : algebraMap _ X.functionField (X.presheaf.germ U z hzU s.1) ≠ 0 :=
    (hs.map (algebraMap (X.presheaf.stalk z) X.functionField)).ne_zero
  have e' : a * X.presheaf.germ U z hzU s.1 = X.presheaf.germ U z hzU r := e
  refine ⟨_, h1 r, _, h1 s.1, h2, ho, ?_⟩
  rw [← map_mul, e']
end GlobalTheory.FieldPair.Model
