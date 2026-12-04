-- Prove2me | solution 1 for GlobalTheory.IsMulBy.mono_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:46:58.024216+00:00
-- url     : https://prove2.me/submissions/751b6a05-9ce9-4564-a803-da1ab92bd994

import Mathlib
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Theorems.hex_1a.hex_cd.Thm_GlobalTheory_IsMulBy_injective_app_iff
import Theorems.hex_87.hex_3e.Thm_GlobalTheory_Cartier_mem_nonzeroLocus_iff
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_14.hex_9d.Thm_GlobalTheory_QCoh_isSMulRegular_sections_iff
import Theorems.hex_1d.hex_ad.Thm_GlobalTheory_QCoh_mono_of_locally_app_injective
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
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.LB (resG_resG resG_self toMod)
open GlobalTheory.QCoh GlobalTheory.Twist
open GlobalTheory.ThickeningDetermines (secIdeal exists_mem_chart associated_germ_sec)
universe v
open GlobalTheory
variable {X : Scheme.{0}} {L : LB X} {F G : X.Modules}
open GlobalTheory.IsMulBy
variable {φ : G ⟶ F} {s : L.Sec}
namespace GlobalTheory.IsMulBy
theorem _root_.solution [IsLocallyNoetherian X] [F.IsQuasicoherent] (H : IsMulBy φ s) (hL : L.IsLB) :
    Mono φ ↔ assPoints F ⊆ nonzeroLocus s := by
  have hb : ∀ (i : L.ι) (V : X.Opens) (h : V ≤ L.U i) (x : X), x ∈ V →
      (x ∈ X.basicOpen (resG X h (s.f i)) ↔ x ∈ nonzeroLocus s) := fun i V h x hx => by
    rw [Cartier.mem_nonzeroLocus_iff s i (h hx), X.mem_basicOpen _ x hx,
      X.mem_basicOpen _ x (h hx)]
    exact iff_of_eq (congrArg IsUnit (Cartier.germ_resG h x hx _))
  refine ⟨fun _ x hx => ?_, fun h => mono_of_locally_app_injective φ fun W x hx => ?_⟩
  · obtain ⟨i, hi⟩ := exists_mem_chart hL x
    obtain ⟨V, hV, hxV, hle⟩ := exists_affine_mem_le x hi
    exact (hb i V hle x hxV).1 ((isSMulRegular_sections_iff hV _).1
      ((H.injective_app_iff i hle).1 (injective_app_of_mono φ V)) ⟨hx, hxV⟩)
  · obtain ⟨i, hi⟩ := exists_mem_chart hL x
    obtain ⟨V, hV, hxV, hle⟩ := exists_affine_mem_le (U := W ⊓ L.U i) x ⟨hx, hi⟩
    exact ⟨V, hxV, hle.trans inf_le_left, (H.injective_app_iff i (hle.trans inf_le_right)).2
      ((isSMulRegular_sections_iff hV _).2 fun y hy => (hb i V _ y hy.2).2 (h hy.1))⟩
end GlobalTheory.IsMulBy
