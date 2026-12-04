-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.span_image_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:16:54.785519+00:00
-- url     : https://prove2.me/submissions/009a6a82-cd2e-4132-913f-d685fc2a28b4

import Definitions.hex_42.hex_23.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_SpanImageEq
import Definitions.hex_e8.hex_f0.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_SpanImageOfSurj
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_bd.hex_40.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_ComparisonZeroWeightBase
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.BasicNotions NumberField
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ
open Formalism.L2.G.Cmp
variable {LL Kf O V W ι : Type} [Field LL] [Field Kf] [CommRing O] [Algebra O Kf] [AddCommGroup V] [Module LL V]
  [AddCommGroup W] [Module Kf W] [Module O W] [IsScalarTower O Kf W] {e : LL →+* Kf}
namespace Formalism.MainNotions.G.CmpJ
theorem _root_.solution (f : V →ₛₗ[e] W) (A : Subring LL) (hA : ∀ a ∈ A, e a ∈ Set.range (algebraMap O Kf))
    (b : ι → V) (S : Set V) (hS : S ⊆ Submodule.span A (Set.range b)) :
    Submodule.span O (f '' S) ≤ Submodule.span O (Set.range fun i => f (b i)) := by
  rw [Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  have hx' := hS hx
  clear hx
  show f x ∈ _
  induction hx' using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i, rfl⟩ := hz
    exact Submodule.subset_span ⟨i, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
  | smul a y _ h1 =>
    obtain ⟨o, ho⟩ := hA a.1 a.2
    have : f (a • y) = o • f y := by
      rw [Subring.smul_def, LinearMap.map_smulₛₗ, ← ho, algebraMap_smul]
    rw [this]
    exact Submodule.smul_mem _ _ h1
end Formalism.MainNotions.G.CmpJ
