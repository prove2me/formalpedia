-- Prove2me | solution 1 for GlobalTheory.LogDR.Chart.HasImage.sub_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:10:24.061623+00:00
-- url     : https://prove2.me/submissions/602c67f2-5188-45cb-a964-507268d01a53

import Mathlib
import Definitions.hex_7d.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DenseInterior_23def473f6482931
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_25.hex_47.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactification_bcf75bfa1b1cbe2d
import Theorems.hex_0a.hex_bb.Thm_GlobalTheory_DeRham_IsLieImage_sub_mem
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.LogKS
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LogDR
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X : Scheme.{0}}
attribute [instance] Chart.ring Chart.alg Chart.grp
variable {t : SAB H X} {V : X.Opens}
open GlobalTheory.LogDR.Chart
variable (c : Chart t V)
variable {c}
namespace GlobalTheory.LogDR.Chart
namespace HasImage
theorem _root_.solution {h h' : HdR c.A} {v : Sp (DualNumber Γ(X, c.U.1)) ⟶ t.G.left} (e : c.HasImage h v)
    (e' : c.HasImage h' v) : h - h' ∈ Fil c.A := by
  obtain ⟨w, a, b⟩ := e
  obtain ⟨w', a', b'⟩ := e'
  obtain rfl : w = w' :=
    Over.OverMorphism.ext (c.cart.1.hom_ext (a.trans a'.symm) ((Over.w w).trans (Over.w w').symm))
  exact b.sub_mem b'
end HasImage
end GlobalTheory.LogDR.Chart
