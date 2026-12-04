-- Prove2me | solution 1 for GlobalTheory.HypLattice.isSelfDualC_crdLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:18:10.927017+00:00
-- url     : https://prove2.me/submissions/3e67bcea-daa9-4831-96a9-99c5c92686e5

import Mathlib
import Definitions.hex_a2.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FlatSpaceComponents
import Definitions.hex_1d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCHyperbolicExtensionLatticeConjStable
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ec.hex_17.Thm_Formalism_L2_Herm_hT_crd
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain
open scoped nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HypLattice
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents Formalism.L2.Herm
variable {D : D7}
namespace GlobalTheory.HypLattice
theorem _root_.solution (Y : HSp D) {Λ : Submodule (𝓞 D.host.E) Y.V} (h : Submodule.IsLattice D.host.E Λ)
    (hd : ∀ y, y ∈ Λ ↔ ∀ x ∈ Λ, Y.hT x y ∈ (algebraMap (𝓞 D.host.E) D.host.E).range) :
    Formalism.IndefR.Datum.IsSelfDualC Y (crdLat Y Λ) := by
  have hm : ∀ y, crd Y y ∈ crdLat Y Λ ↔ y ∈ Λ := fun y =>
    ⟨fun ⟨x, hx, hxy⟩ => (crd Y).injective hxy ▸ hx, fun hy => ⟨y, hy, rfl⟩⟩
  refine ⟨⟨h.fg.map _, ?_⟩, fun y => ?_⟩
  · have h1 : (crdLat Y Λ : Set (Fin Y.rank → D.host.E)) = Y.frame.equivFun.toLinearMap '' (Λ : Set Y.V) := rfl
    rw [h1, ← Submodule.map_span, h.span_eq_top, Submodule.map_top, LinearEquiv.range]
  · obtain ⟨y, rfl⟩ := (crd Y).surjective y
    rw [hm, hd]
    constructor
    · rintro H _ ⟨x, hx, rfl⟩
      obtain ⟨b, hb⟩ := H x hx
      exact ⟨b, hb.trans (hT_crd D.sp.cm Y x y)⟩
    · intro H x hx
      obtain ⟨b, hb⟩ := H (crd Y x) ((hm x).2 hx)
      exact ⟨b, hb.trans (hT_crd D.sp.cm Y x y).symm⟩
end GlobalTheory.HypLattice
