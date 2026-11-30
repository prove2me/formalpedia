-- Prove2me | solution 1 for GlobalTheory.ZH.TorusFibre.exists_sec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:42:04.123211+00:00
-- url     : https://prove2.me/submissions/8d51e1a3-8089-45ae-b345-2ac4f64d9ffc

import Mathlib
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_e9.hex_ee.Def_Development_AbelianVarietyTheory_Statements_LocalTrivialization_LocTrivOfRetraction
import Definitions.hex_9d.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LinCombTrivG
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_45.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ShortSquareFormIff
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_f0.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CoeffSymmSum
import Definitions.hex_d1.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ExistsMultiplicativeGroup
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] SplitExt.free SplitExt.finite
noncomputable section
open GlobalTheory GlobalTheory.ZH
open GlobalTheory.ZH.TorusFibre
variable {k : Type} [Field k]
namespace GlobalTheory.ZH.TorusFibre
theorem _root_.solution (E : SplitExt (Sp k)) (G : Over (Sp k)) [GrpObj G] [IsCommMonObj G] (D : E.GtDatum G)
    (ha : IsAffine E.B.left) (j : E.ChartIdx) (hj : ⊤ ≤ E.chart j) (S : Finset E.X) :
    ∃ φ : ((trivPre E G D ha j hj).H 1).Sec, ∀ α l,
      (α ∈ S → (trivPre E G D ha j hj).wt φ α l = 1) ∧ (α ∉ S → (trivPre E G D ha j hj).wt φ α l = 0) := by
  classical
  let e := Equiv.ofBijective _ (D.coord j ⊤ (isAffineOpen_top _) hj)
  let p : AddMonoidAlgebra Γ(E.B.left, ⊤) E.X := ∑ α ∈ S, AddMonoidAlgebra.single α 1
  refine ⟨⟨fun _ => e p, fun i i' => ?_⟩, fun α l => ?_⟩
  · have : ((trivPre E G D ha j hj).H 1).g i i' = 1 := by
      show pullU _ _ 1 ^ 1 = 1
      rw [map_one, one_pow]
    rw [this, Units.val_one, _root_.one_mul]
    rfl
  · have : (trivPre E G D ha j hj).wt (d := 1) ⟨fun _ => e p, by
        intro i i'
        have : ((trivPre E G D ha j hj).H 1).g i i' = 1 := by
          show pullU _ _ 1 ^ 1 = 1
          rw [map_one, one_pow]
        rw [this, Units.val_one, _root_.one_mul]
        rfl⟩ α l = (e.symm (e p)).coeff α := rfl
    rw [this, Equiv.symm_apply_apply]
    constructor <;> intro h <;> simp [p, Finsupp.finsetSum_apply, Finsupp.single_apply, h] <;> rfl
end GlobalTheory.ZH.TorusFibre
