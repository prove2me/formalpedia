-- Prove2me | solution 1 for GlobalTheory.IsAmpleLB.eventually_isGloballyGenerated_twistZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:10:45.729747+00:00
-- url     : https://prove2.me/submissions/743cb472-bdbc-4786-9259-7b80463bd2af

import Mathlib
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_7b.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_PreservesFiniteColimitsTwistFunctor
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_d4.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsResMEqMulSecOfEqZpowSec
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Theorems.hex_f5.hex_3b.Thm_GlobalTheory_QCoh_spanStalks_of_forall_exists_affine
import Theorems.hex_99.hex_d5.Thm_GlobalTheory_Twist_eventually_exists_span_resM_eq_top
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_6b.hex_da.Thm_GlobalTheory_IsAmpleLB_exists_cover
import Theorems.hex_15.hex_2f.Thm_GlobalTheory_IsAmpleLB_quasiSeparatedSpace
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_cc.hex_05.Thm_GlobalTheory_Twist_isQuasicoherent_twist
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
open GlobalTheory.LB (resG_resG resG_self homOfLinear toMod)
open GlobalTheory.Twist (resM resM_resM resM_smul app_resM germ_resM)
open GlobalTheory
open QCoh Twist
variable {X : Scheme.{0}} {L M : LB X} {F : X.Modules}
namespace GlobalTheory
namespace IsAmpleLB
theorem _root_.solution (h : IsAmpleLB L) (F : X.Modules)
    [IsFiniteQC F] : ∀ᶠ n : ℤ in atTop, IsGloballyGenerated (twistZ F L n) := by
  have := h.compactSpace
  have := h.quasiSeparatedSpace
  obtain ⟨d, hd, N, σ, hσ, ha⟩ := h.exists_cover
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  obtain ⟨K, hK⟩ := eventually_atTop.1 ((eventually_all_finset (Finset.Ico (0 : ℤ) d)).2 fun r _ =>
    eventually_all.2 fun i =>
      eventually_exists_span_resM_eq_top (F := F) h.isLB (d := d) (σ i) (ha i) r)
  refine eventually_atTop.2 ⟨K * d, fun n hn => ?_⟩
  have h₁ : (K : ℤ) ≤ n / d := (Int.le_ediv_iff_mul_le hd').2 hn
  have h₂ : ((n / d).toNat : ℤ) = n / d := Int.toNat_of_nonneg (by omega)
  choose m a hs using fun i => hK (n / d).toNat (by omega) (n % d)
    (Finset.mem_Ico.2 ⟨Int.emod_nonneg _ hd'.ne', Int.emod_lt_of_pos _ hd'⟩) i n
    (by rw [h₂]; exact Int.emod_add_ediv_mul n d)
  have := isQuasicoherent_twist (F := F) (isLB_lbZPow h.isLB n)
  refine (spanStalks_of_forall_exists_affine (fun p : Σ i, Fin (m i) => a p.1 p.2)
    fun x => ?_).isGloballyGenerated
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hσ.ge (Set.mem_univ x))
  refine ⟨_, ha i, hi, top_le_iff.1 ((hs i).ge.trans (Submodule.span_mono ?_))⟩
  rintro _ ⟨j, rfl⟩
  exact ⟨⟨i, j⟩, rfl⟩
end IsAmpleLB
end GlobalTheory
