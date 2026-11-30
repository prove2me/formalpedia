-- Prove2me | solution 1 for GlobalTheory.LogDR.IsCanLattice.eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:10:27.245224+00:00
-- url     : https://prove2.me/submissions/6d4087df-073f-47b5-b025-e88de3615823

import Mathlib
import Definitions.hex_7d.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DenseInterior_23def473f6482931
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_25.hex_47.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactification_bcf75bfa1b1cbe2d
import Theorems.hex_99.hex_9c.Thm_GlobalTheory_LogDR_IsNabla_add
import Theorems.hex_fa.hex_30.Thm_GlobalTheory_LogDR_IsNabla_smul
import Theorems.hex_f0.hex_44.Thm_GlobalTheory_Cris_Thick_Hom_mem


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
namespace GlobalTheory.LogDR
namespace IsCanLattice
theorem _root_.solution {K : Type} [CommRing K] {s : X ⟶ Sp K} {c : Chart t V}
    {L : Submodule Γ(X, c.U.1) (HdR c.A)} (h : IsCanLattice s c L)
    (hs : Function.Surjective (algebraMap Γ(X, c.U.1) c.S)) : L = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ ?_
  have hx : x ∈ Submodule.span c.S (L : Set (HdR c.A)) := h.2.2.1 ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy => exact hy
  | zero => exact zero_mem _
  | add y z _ _ hy hz => exact add_mem (hy trivial) (hz trivial)
  | smul a y _ hy =>
    obtain ⟨r, rfl⟩ := hs a
    rw [algebraMap_smul]
    exact L.smul_mem r (hy trivial)
end IsCanLattice
end GlobalTheory.LogDR
