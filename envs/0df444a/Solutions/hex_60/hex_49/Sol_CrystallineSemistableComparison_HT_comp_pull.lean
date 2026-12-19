-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.comp_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T07:48:01.030364+00:00
-- url     : https://prove2.me/submissions/afa130b6-fc83-48f7-b601-3d32b1b606ae

import Mathlib
import Definitions.hex_d9.hex_18.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsFirstChernClassInFamily
import Definitions.hex_14.hex_05.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_RedPullPd
import Theorems.hex_a9.hex_c1.Thm_CrystallineSemistableComparison_SH_idc
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4a.hex_ae.Thm_CrystallineSemistableComparison_HT_pd_square
import Theorems.hex_44.hex_ab.Thm_CrystallineSemistableComparison_SH_base_map
import Theorems.hex_f0.hex_72.Thm_GlobalTheory_CompanionTheory_PerfFil_red_cris
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

/- Private copy of CrystallineSemistableComparison.HT.red_pull_pd with its own proof. -/
section
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers GroundTheory.PAdicHodge Formalism.Per6
universe u v w
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open PAlg
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
variable {O : Type} [CommRing O] (F : B.Fn O) (κ : O →+* OC l)
variable {F} {F' : B.Fn O}
namespace CrystallineSemistableComparison.HT
private theorem _root_.CrystallineSemistableComparison.HT.red_pull_pd (u : B.Fn.Map F F') (r n j : ℕ) (x : CH.H (B.pdS (B.Lc F' κ false (n + 1)) ((base l).cris (n + 1)) r).fn j) :
    (pdOm (CrystallineSemistableComparison.SH.redM F κ false n) (RingHom.id _) (B.red_cris _ n.le_succ) r).pull j
        ((pdOm (CrystallineSemistableComparison.SH.pullM κ u false (n + 1)) (RingHom.id _) (CrystallineSemistableComparison.SH.idc _) r).pull j x) =
      (pdOm (CrystallineSemistableComparison.SH.pullM κ u false n) (RingHom.id _) (CrystallineSemistableComparison.SH.idc _) r).pull j
        ((pdOm (CrystallineSemistableComparison.SH.redM F' κ false n) (RingHom.id _) (B.red_cris _ n.le_succ) r).pull j x) :=
  pd_square (CrystallineSemistableComparison.SH.pullM κ u false (n + 1)) (CrystallineSemistableComparison.SH.redM F κ false n) (CrystallineSemistableComparison.SH.redM F' κ false n)
    (CrystallineSemistableComparison.SH.pullM κ u false n) (CrystallineSemistableComparison.SH.idc _) (B.red_cris _ n.le_succ) (B.red_cris _ n.le_succ) (CrystallineSemistableComparison.SH.idc _)
    (fun r => (CrystallineSemistableComparison.SH.idc ((base l).red n.le_succ) r).symm) (CrystallineSemistableComparison.SH.base_map u (B.red_κb κ false n.le_succ)) r j x
end CrystallineSemistableComparison.HT
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers GroundTheory.PAdicHodge Formalism.Per6
universe u v w
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open PAlg
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
variable {M N : Model l K} {r r' j : ℕ}
namespace CrystallineSemistableComparison.HT
theorem _root_.solution (u : M.X ⟶ N.X) (hu : u ≫ N.p = M.p) {x : Fam N r j} (hx : Comp x) : Comp (pullS u hu x) := fun n =>
  (red_pull_pd (okToOC l K) (B.schMap u hu) r n j (x (n + 1))).trans
    (congrArg ((pdOm (CrystallineSemistableComparison.SH.pullM (okToOC l K) (B.schMap u hu) false n) (RingHom.id _) (CrystallineSemistableComparison.SH.idc _) r).pull j) (hx n))
end CrystallineSemistableComparison.HT
set_option allowUnsafeReducibility true in
attribute [local instance_reducible] solution
