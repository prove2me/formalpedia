-- Prove2me | solution 1 for GlobalTheory.Twist.SecModule.mem_awayPiece_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:39:22.122805+00:00
-- url     : https://prove2.me/submissions/c6a4266c-6030-407c-9c6e-f86c24ad996e

import Mathlib
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_d4.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsResMEqMulSecOfEqZpowSec
import Definitions.hex_7b.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AwayEquivAwayFracEqIff
import Theorems.hex_a7.hex_6e.Thm_GlobalTheory_Twist_SecModule_awayEquiv_awayFrac_eq_iff
import Theorems.hex_43.hex_4f.Thm_GlobalTheory_Twist_bijective_mulSecOfEq_app
import Theorems.hex_8a.hex_a2.Thm_GlobalTheory_Twist_eventually_exists_resM_eq_mulSecOfEq_zpowSec
import Theorems.hex_0c.hex_52.Thm_GlobalTheory_Twist_nonzeroLocus_le_zpowSec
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Filter DirectSum
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (resG_resG resG_self)
open GlobalTheory
open GlobalTheory.Twist
variable {X : Scheme.{0}} {F : X.Modules} {L : LB X} {m n : ℤ}
variable {U V W : X.Opens}
open GlobalTheory.Twist.SecModule
variable [F.IsQuasicoherent] (hL : L.IsLB) (σ : LB.Sec (lbZPow L m))
  (hW : IsCompact (W : Set X)) (hW' : IsQuasiSeparated (W : Set X)) (h : V ≤ W)
  (hV : V = W ⊓ Out.nonzeroLocus σ)
namespace GlobalTheory.Twist.SecModule
theorem _root_.solution (z : LocalizedModule.Away (SecRing.of m σ) (SecModule F L W)) :
    z ∈ awayPiece F σ W n ↔ ∃ b : Γ(twistZ F L n, V), awayEquiv hL σ hW hW' h hV z = of n b := by
  constructor
  · rintro ⟨k, a, rfl⟩
    obtain ⟨b, hb⟩ := (bijective_mulSecOfEq_app (F := F) hL (zpowSec σ k) (n := n) rfl
      ((hV.le.trans inf_le_right).trans (nonzeroLocus_le_zpowSec hL σ k))).2 (resM _ h a)
    exact ⟨b, (awayEquiv_awayFrac_eq_iff hL σ hW hW' h hV k rfl a b).2 hb.symm⟩
  · rintro ⟨b, hb⟩
    obtain ⟨k, hk⟩ := (eventually_exists_resM_eq_mulSecOfEq_zpowSec hL σ hW hW' h hV b).exists
    obtain ⟨a, ha⟩ := hk _ rfl
    exact ⟨k, a, (awayEquiv hL σ hW hW' h hV).injective
      (((awayEquiv_awayFrac_eq_iff hL σ hW hW' h hV k rfl a b).2 ha).trans hb.symm)⟩
end GlobalTheory.Twist.SecModule
