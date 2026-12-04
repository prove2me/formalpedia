-- Prove2me | solution 1 for GlobalTheory.IsMulBy.support_cokernel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:15:06.229282+00:00
-- url     : https://prove2.me/submissions/41e578f9-5eed-405c-b476-adbd076943b4

import Mathlib
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Theorems.hex_aa.hex_e0.Thm_P2M_GlobalTheory_IsMulBy_stalkLinear___eq_zero_iff_3ed05f9940e8
import Theorems.hex_da.hex_69.Thm_GlobalTheory_IsMulBy_support_cokernel_subset
import Theorems.hex_87.hex_3e.Thm_GlobalTheory_Cartier_mem_nonzeroLocus_iff
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_bf.hex_31.Thm_GlobalTheory_QCoh_notMem_support_iff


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
theorem _root_.solution [IsFiniteQC F] (H : IsMulBy φ s) (hL : L.IsLB) :
    support (cokernel φ) = support F \ nonzeroLocus s := by
  refine H.support_cokernel_subset.antisymm fun x ⟨hx, hs⟩ => by_contra fun h => ?_
  obtain ⟨i, hi⟩ := exists_mem_chart hL x
  have := notMem_support_iff.1 h
  have h₁ : X.presheaf.germ _ x hi (s.f i) ∈ IsLocalRing.maximalIdeal _ := fun hu =>
    hs ((Cartier.mem_nonzeroLocus_iff s i hi).2 ((X.mem_basicOpen _ x hi).2 hu))
  have h₂ := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (IsLocalRing.maximalIdeal _)
    (⊤ : Submodule (X.presheaf.stalk x) (F.presheaf.stalk x :)) Module.Finite.fg_top
    (fun t _ => by
      obtain ⟨u, rfl⟩ := (H.stalkLinear_π_eq_zero_iff i hi t).1 (Subsingleton.elim _ _)
      exact Submodule.smul_mem_smul h₁ trivial) (IsLocalRing.maximalIdeal_le_jacobson _)
  exact notMem_support_iff.2 (subsingleton_of_forall_eq 0 fun t => h₂.le trivial) hx
end GlobalTheory.IsMulBy
