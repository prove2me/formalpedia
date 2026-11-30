-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FormalAlg.rootIso_isGen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:46:02.484047+00:00
-- url     : https://prove2.me/submissions/be09693f-5df8-4cf4-bb58-6c585564faae

import Mathlib
import Definitions.hex_73.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonzeroLocusSecMonoConst
import Definitions.hex_d6.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LineBundleRootFromRelations
import Theorems.hex_8f.hex_68.Thm_GlobalTheory_CompanionTheory_FormalAlg_rootRatio_pow
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalAlg
variable {X : Scheme.{0}} {Q : LB X} {k : ℕ} (hk : 1 ≤ k) {τ : Type} (u : (Fin k → τ) → LB.Sec Q)
variable {u}
variable (u)
variable {u}
namespace GlobalTheory.CompanionTheory.FormalAlg
theorem _root_.solution (h : VeroneseRel u) : (rootIso hk h).IsGen := by
  rintro ⟨c, i⟩ ⟨c', i'⟩
  let A := pw (rootLB hk h) (k : ℤ)
  have hp : Q.U c ⊓ A.U i ⊓ (Q.U c' ⊓ A.U i') ≤ Q.U c := inf_le_left.trans inf_le_left
  have hq : Q.U c ⊓ A.U i ⊓ (Q.U c' ⊓ A.U i') ≤ A.U i := inf_le_left.trans inf_le_right
  have hp' : Q.U c ⊓ A.U i ⊓ (Q.U c' ⊓ A.U i') ≤ Q.U c' := inf_le_right.trans inf_le_left
  have hq' : Q.U c ⊓ A.U i ⊓ (Q.U c' ⊓ A.U i') ≤ A.U i' := inf_le_right.trans inf_le_right
  have key : res (le_inf hp hq) (@id (Γ(X, Q.U c ⊓ A.U i)ˣ) ((rootIso hk h).s (c, i))) *
      res (le_inf hq hq') (A.g i i') = res (le_inf hp hp') (Q.g c c') *
        res (le_inf hp' hq') (@id (Γ(X, Q.U c' ⊓ A.U i')ˣ) ((rootIso hk h).s (c', i'))) := by
    refine Units.ext ?_
    have eg : resG X (le_inf hq hq') (A.g i i').val =
        resG X (show _ ≤ rootChart u (show τ from i) from hq) (rootRatio hk u i i') ^ k := by
      have : A.g i i' = (rootG hk h i i') ^ k := by
        change (rootG hk h i i') ^ (k : ℤ) = _
        exact zpow_natCast _ _
      rw [this, Units.val_pow_eq_pow_val]
      exact (map_pow (resG X (le_inf hq hq')) _ k).trans (congrArg (· ^ k) (resG_resG _ _ _))
    change resG X (le_inf hp hq) (resG X inf_le_left ((u fun _ => (show τ from i)).f c)) *
        resG X (le_inf hq hq') (A.g i i').val =
      resG X (le_inf hp hp') (Q.g c c').val *
        resG X (le_inf hp' hq') (resG X inf_le_left ((u fun _ => (show τ from i')).f c'))
    rw [resG_resG, resG_resG, ← sec_compat _ c c' hp hp', eg, mul_comm]
    exact rootRatio_pow hk h _ _ _
  change res (le_inf hp hq) (@id (Γ(X, Q.U c ⊓ A.U i)ˣ) ((rootIso hk h).s (c, i))) =
    res (le_inf hp hp') (Q.g c c') * (res (le_inf hq hq') (A.g i i'))⁻¹ *
      res (le_inf hp' hq') (@id (Γ(X, Q.U c' ⊓ A.U i')ˣ) ((rootIso hk h).s (c', i')))
  rw [mul_right_comm, ← key, mul_inv_cancel_right]
end GlobalTheory.CompanionTheory.FormalAlg
