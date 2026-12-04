-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.locFree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:59:06.017785+00:00
-- url     : https://prove2.me/submissions/3fee3bd4-5f4a-4cd4-8326-fd1f3b9c5d87

import Definitions.hex_bd.hex_40.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_ComparisonZeroWeightBase
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_22.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_AlgebraMapUnitZpow
import Theorems.hex_3d.hex_91.Thm_Formalism_MainNotions_G_CmpJ_free_gen
import Theorems.hex_cb.hex_62.Thm_Formalism_BasicNotions_D7_val_nonneg_iff
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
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
open Formalism.L2.G.Cmp IsDiscreteValuationRing
variable {D : D7} (c : LatCmp D) (Tw : TwForms D) (u : D.what₂.Word) (μ : D.what₂.Tup) (w : D.what₂.places.Pl)
  (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w))
namespace Formalism.MainNotions.G.CmpJ
theorem _root_.solution (j : ℕ) : LocFree Tw u μ w j := by
  obtain ⟨S0, hS0⟩ := ((Tw.fm u μ).lat_good j).2.1
  have hO : ∀ r : 𝓞 D.what₂.LL, (r : D.what₂.LL) ∈ Formalism.BasicNotions.intW D.what₂.places w := fun r =>
    (D.val_nonneg_iff w _).2 ((D.plEq w).valuation_le_one r)
  have h1 : Formalism.BasicNotions.locW D.what₂.places w ((Tw.fm u μ).lat j).L =
      Submodule.span (Formalism.BasicNotions.intW D.what₂.places w) (S0 : Set ((Tw.fm u μ).lat j).V) := by
    unfold Formalism.BasicNotions.locW
    apply le_antisymm
    · rw [Submodule.span_le]
      intro x hx
      rw [SetLike.mem_coe, ← hS0] at hx
      show x ∈ _
      induction hx using Submodule.span_induction with
      | mem z hz => exact Submodule.subset_span hz
      | zero => exact Submodule.zero_mem _
      | add y z _ _ h1 h2 => exact Submodule.add_mem _ h1 h2
      | smul r y _ h1 =>
        have : r • y = (⟨(r : D.what₂.LL), hO r⟩ : Formalism.BasicNotions.intW D.what₂.places w) • y :=
          (algebraMap_smul D.what₂.LL r y).symm
        rw [this]
        exact Submodule.smul_mem _ _ h1
    · apply Submodule.span_mono
      intro x hx
      rw [SetLike.mem_coe, ← hS0]
      exact Submodule.subset_span hx
  have h2 : Submodule.span D.what₂.LL (S0 : Set ((Tw.fm u μ).lat j).V) = ⊤ := by
    rw [eq_top_iff, ← ((Tw.fm u μ).lat_good j).2.2, Submodule.span_le]
    intro x hx
    rw [SetLike.mem_coe, ← hS0] at hx
    show x ∈ _
    induction hx using Submodule.span_induction with
    | mem z hz => exact Submodule.subset_span hz
    | zero => exact Submodule.zero_mem _
    | add y z _ _ h1 h2 => exact Submodule.add_mem _ h1 h2
    | smul r y _ h1 =>
      rw [← algebraMap_smul D.what₂.LL r y]
      exact Submodule.smul_mem _ _ h1
  obtain ⟨ι, b, hb⟩ := free_gen (Formalism.BasicNotions.intW D.what₂.places w) (D.what₂.places.val w) (fun _ => Iff.rfl) S0 h2
  exact ⟨ι, b, h1.trans hb⟩
end Formalism.MainNotions.G.CmpJ
