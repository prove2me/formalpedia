-- Prove2me | solution 1 for GlobalTheory.Twist.eventually_exists_span_resM_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:05:16.896986+00:00
-- url     : https://prove2.me/submissions/9967cd52-a15c-4ecf-a726-dd9e8d451e66

import Mathlib
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_7b.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_PreservesFiniteColimitsTwistFunctor
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_d4.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsResMEqMulSecOfEqZpowSec
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_43.hex_4f.Thm_GlobalTheory_Twist_bijective_mulSecOfEq_app
import Theorems.hex_8a.hex_a2.Thm_GlobalTheory_Twist_eventually_exists_resM_eq_mulSecOfEq_zpowSec
import Theorems.hex_98.hex_25.Thm_GlobalTheory_Twist_isFiniteQC_twist
import Theorems.hex_0c.hex_52.Thm_GlobalTheory_Twist_nonzeroLocus_le_zpowSec
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
namespace Twist
theorem _root_.solution [CompactSpace X] [QuasiSeparatedSpace X]
    [IsFiniteQC F] (hL : L.IsLB) {d : ℤ} (σ : LB.Sec (lbZPow L d))
    (hσ : IsAffineOpen (nonzeroLocus σ)) (r : ℤ) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℤ, r + k * d = n → ∃ (m : ℕ) (a : Fin m → Γ(twistZ F L n, ⊤)),
      Submodule.span Γ(X, nonzeroLocus σ)
        (Set.range fun j => resM _ (le_top : nonzeroLocus σ ≤ ⊤) (a j)) = ⊤ := by
  have := isFiniteQC_twist (F := F) (isLB_lbZPow hL r)
  have := finite_sections (twistZ F L r) hσ
  obtain ⟨m, b, hb⟩ := Module.Finite.exists_fin (R := Γ(X, nonzeroLocus σ))
    (M := Γ(twistZ F L r, nonzeroLocus σ))
  refine (eventually_all.2 fun j => eventually_exists_resM_eq_mulSecOfEq_zpowSec hL σ (W := ⊤)
    isCompact_univ isQuasiSeparated_univ le_top (top_inf_eq _).symm (b j)).mono fun k hk n hn => ?_
  choose a ha using fun j => hk j n hn
  refine ⟨m, a, ?_⟩
  have e := congrArg (Submodule.map (appLinear (mulSecOfEq F (zpowSec σ k) hn) _)) hb
  rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top,
    (LinearMap.range_eq_top (f := appLinear (mulSecOfEq F (zpowSec σ k) hn) _)).2
    (bijective_mulSecOfEq_app hL _ hn (nonzeroLocus_le_zpowSec hL σ k)).2] at e
  rw [← e]
  exact congrArg (fun f => Submodule.span _ (Set.range f)) (funext ha)
end Twist
end GlobalTheory
