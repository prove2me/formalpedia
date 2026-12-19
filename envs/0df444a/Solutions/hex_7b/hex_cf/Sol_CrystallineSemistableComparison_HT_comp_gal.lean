-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.comp_gal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T07:47:53.514565+00:00
-- url     : https://prove2.me/submissions/7d355271-a5c9-4bb1-b7de-0ffe4b6e5e75

import Mathlib
import Definitions.hex_d9.hex_18.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsFirstChernClassInFamily
import Definitions.hex_14.hex_05.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_RedPullPd
import Theorems.hex_7c.hex_17.Thm_CrystallineSemistableComparison_PAlg_galBase_cris
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4a.hex_ae.Thm_CrystallineSemistableComparison_HT_pd_square
import Theorems.hex_6a.hex_6d.Thm_CrystallineSemistableComparison_SH_base_base
import Theorems.hex_10.hex_f7.Thm_CrystallineSemistableComparison_SH_red_galBase
import Theorems.hex_f0.hex_72.Thm_GlobalTheory_CompanionTheory_PerfFil_red_cris
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id

/- Private copy of CrystallineSemistableComparison.HT.red_gal_pd with its own proof. -/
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
namespace CrystallineSemistableComparison.HT
private theorem _root_.CrystallineSemistableComparison.HT.red_gal_pd (σ : Gal(PadicAlgCl l/K)) (hσ : ∀ x, galOC σ (κ x) = κ x) (r n j : ℕ)
    (x : CH.H (B.pdS (B.Lc F κ false (n + 1)) ((base l).cris (n + 1)) r).fn j) :
    (pdOm (CrystallineSemistableComparison.SH.redM F κ false n) (RingHom.id _) (B.red_cris _ n.le_succ) r).pull j
        ((pdOm (CrystallineSemistableComparison.SH.galM F κ σ hσ false (n + 1)) (ACris.galCris σ) (galBase_cris σ (n + 1)) r).pull j x) =
      (pdOm (CrystallineSemistableComparison.SH.galM F κ σ hσ false n) (ACris.galCris σ) (galBase_cris σ n) r).pull j
        ((pdOm (CrystallineSemistableComparison.SH.redM F κ false n) (RingHom.id _) (B.red_cris _ n.le_succ) r).pull j x) :=
  pd_square (CrystallineSemistableComparison.SH.galM F κ σ hσ false (n + 1)) (CrystallineSemistableComparison.SH.redM F κ false n) (CrystallineSemistableComparison.SH.redM F κ false n)
    (CrystallineSemistableComparison.SH.galM F κ σ hσ false n) (galBase_cris σ (n + 1)) (B.red_cris _ n.le_succ) (B.red_cris _ n.le_succ) (galBase_cris σ n)
    (CrystallineSemistableComparison.SH.red_galBase σ n)
    (CrystallineSemistableComparison.SH.base_base F (B.gal_κb κ σ hσ false (n + 1)) (B.red_κb κ false n.le_succ) (B.red_κb κ false n.le_succ)
      (B.gal_κb κ σ hσ false n)) r j x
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
theorem _root_.solution (σ : K.fixingSubgroup) {x : Fam M r j} (hx : Comp x) : Comp (galS σ x) := fun n =>
  (red_gal_pd (B.schFn M.p) (okToOC l K) (IntermediateField.fixingSubgroupEquiv K σ) (galOC_okToOC _) r n j (x (n + 1))).trans
    (congrArg ((pdOm (CrystallineSemistableComparison.SH.galM (B.schFn M.p) (okToOC l K) (IntermediateField.fixingSubgroupEquiv K σ) (galOC_okToOC _) false n)
      (ACris.galCris (IntermediateField.fixingSubgroupEquiv K σ)) (galBase_cris _ n) r).pull j) (hx n))
end CrystallineSemistableComparison.HT
set_option allowUnsafeReducibility true in
attribute [local instance_reducible] solution
