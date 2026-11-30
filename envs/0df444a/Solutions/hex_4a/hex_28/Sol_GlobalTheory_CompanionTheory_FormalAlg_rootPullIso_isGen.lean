-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FormalAlg.rootPullIso_isGen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:24:49.916877+00:00
-- url     : https://prove2.me/submissions/2dea2df7-e49b-4052-9be5-b2345a83a5f2

import Mathlib
import Definitions.hex_73.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonzeroLocusSecMonoConst
import Definitions.hex_d6.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LineBundleRootFromRelations
import Theorems.hex_4a.hex_fd.Thm_GlobalTheory_CompanionTheory_FormalAlg_appLE_rootRatio_mul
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
variable {Y : Scheme.{0}} (b : Y ⟶ X) {L : LB Y} {d D : ℤ} (hD : d * k = D)
  (a : τ → LB.Sec (pw L d)) (θ : LB.Iso (Q.pull b) (pw L D))
namespace GlobalTheory.CompanionTheory.FormalAlg
theorem _root_.solution (h : VeroneseRel u) (hQ : Q.IsLB) (hL : L.IsLB)
    (hm : ∀ w, SecMaps θ (secPull (u w) b) (secMono hD a w)) :
    (rootPullIso hk b hD a θ h hQ hL hm).IsGen := by
  rintro ⟨l, i⟩ ⟨l', i'⟩
  let P := (rootLB hk h).pull b
  let M := pw L d
  have hp : M.U l ⊓ P.U i ⊓ (M.U l' ⊓ P.U i') ≤ M.U l := inf_le_left.trans inf_le_left
  have hq : M.U l ⊓ P.U i ⊓ (M.U l' ⊓ P.U i') ≤ P.U i := inf_le_left.trans inf_le_right
  have hp' : M.U l ⊓ P.U i ⊓ (M.U l' ⊓ P.U i') ≤ M.U l' := inf_le_right.trans inf_le_left
  have hq' : M.U l ⊓ P.U i ⊓ (M.U l' ⊓ P.U i') ≤ P.U i' := inf_le_right.trans inf_le_right
  have hi : M.U l ⊓ P.U i ⊓ (M.U l' ⊓ P.U i') ≤ b ⁻¹ᵁ rootChart u (i ⟨⟩) :=
    hq.trans (pull_U (rootLB hk h) b i).le
  have key : res (le_inf hp hq)
        (@id (Γ(Y, M.U l ⊓ P.U i)ˣ) ((rootPullIso hk b hD a θ h hQ hL hm).s (l, i))) *
      res (le_inf hq hq') (P.g i i') = res (le_inf hp hp') (M.g l l') *
        res (le_inf hp' hq')
          (@id (Γ(Y, M.U l' ⊓ P.U i')ˣ) ((rootPullIso hk b hD a θ h hQ hL hm).s (l', i'))) := by
    refine Units.ext ?_
    have eg : resG Y (le_inf hq hq') (P.g i i').val =
        (b.appLE _ _ hi).hom (rootRatio hk u (i ⟨⟩) (i' ⟨⟩)) := by
      have e := congrArg (fun v => resG Y (le_inf hq hq') (Units.val v)) (pull_g (rootLB hk h) b i i')
      refine e.trans ?_
      change resG Y _ (resG Y _ ((b.app _).hom (resG X inf_le_left (rootRatio hk u (i ⟨⟩) (i' ⟨⟩))))) = _
      refine (resG_resG _ _ _).trans ?_
      refine (congrArg (resG Y _) (app_resG b _ _)).trans ?_
      refine (resG_resG _ _ _).trans ?_
      rfl
    change resG Y (le_inf hp hq) (resG Y inf_le_left ((a (i ⟨⟩)).f l)) *
        resG Y (le_inf hq hq') (P.g i i').val =
      resG Y (le_inf hp hp') (M.g l l').val *
        resG Y (le_inf hp' hq') (resG Y inf_le_left ((a (i' ⟨⟩)).f l'))
    rw [resG_resG, resG_resG, ← sec_compat _ l l' hp hp', eg, mul_comm]
    exact appLE_rootRatio_mul hk b hD a θ hQ hL hm _ hi l hp
  change res (le_inf hp hq)
      (@id (Γ(Y, M.U l ⊓ P.U i)ˣ) ((rootPullIso hk b hD a θ h hQ hL hm).s (l, i))) =
    res (le_inf hp hp') (M.g l l') * (res (le_inf hq hq') (P.g i i'))⁻¹ *
      res (le_inf hp' hq')
        (@id (Γ(Y, M.U l' ⊓ P.U i')ˣ) ((rootPullIso hk b hD a θ h hQ hL hm).s (l', i')))
  rw [mul_right_comm, ← key, mul_inv_cancel_right]
end GlobalTheory.CompanionTheory.FormalAlg
