-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FormalAlg.appLE_rootRatio_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:41:37.189952+00:00
-- url     : https://prove2.me/submissions/38adfece-dd42-4697-8efa-49715ce5fbbf

import Mathlib
import Definitions.hex_73.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonzeroLocusSecMonoConst
import Definitions.hex_d6.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LineBundleRootFromRelations
import Theorems.hex_4e.hex_3a.Thm_GlobalTheory_CompanionTheory_FormalAlg_prod_update_mul
import Theorems.hex_95.hex_62.Thm_GlobalTheory_CompanionTheory_FormalAlg_appLE_rootRatio_chart
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_AffineThickening_Lifts_pow
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_da.hex_41.Thm_GlobalTheory_Cartier_nonzeroLocus_secPull
import Theorems.hex_3e.hex_47.Thm_GlobalTheory_ProjSpace_resG_appLE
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
theorem _root_.solution (hQ : Q.IsLB) (hL : L.IsLB)
    (hm : ∀ w, SecMaps θ (secPull (u w) b) (secMono hD a w)) {W : Y.Opens} {i : τ} (j : τ)
    (hi : W ≤ b ⁻¹ᵁ rootChart u i) (p : L.ι) (hp : W ≤ L.U p) :
    (b.appLE _ W hi).hom (rootRatio hk u i j) * resG Y hp (chartFn (a i) p) =
      resG Y hp (chartFn (a j) p) := by
  have hnz : W ≤ nonzeroLocus (secPull (u fun _ => i) b) := hi.trans (nonzeroLocus_secPull _ _).ge
  refine ext_charts (secPull (u fun _ => i) b) hnz fun c' => ?_
  have hc' : W ⊓ (Q.pull b).U c' ≤ (Q.pull b).U c' := inf_le_right
  have hp' : W ⊓ (Q.pull b).U c' ≤ L.U p := inf_le_left.trans hp
  have hi' : W ⊓ (Q.pull b).U c' ≤ b ⁻¹ᵁ rootChart u i := inf_le_left.trans hi
  have hcb : W ⊓ (Q.pull b).U c' ≤ b ⁻¹ᵁ Q.U (c' ⟨⟩) := hc'.trans (pull_U Q b c').le
  let α : τ → Γ(Y, W ⊓ (Q.pull b).U c') := fun i => resG Y hp' (chartFn (a i) p)
  let β : (Fin k → τ) → Γ(Y, W ⊓ (Q.pull b).U c') :=
    fun w => (b.appLE (Q.U (c' ⟨⟩)) _ hcb).hom ((u w).f (c' ⟨⟩))
  let ρ : Γ(Y, W ⊓ (Q.pull b).U c') := (b.appLE _ _ hi').hom (rootRatio hk u i j)
  let t : Γ(Y, W ⊓ (Q.pull b).U c') := resG Y (le_inf hp' hc' : _ ≤ (pw L D).U p ⊓ (Q.pull b).U c')
    (@id (Γ(Y, (pw L D).U p ⊓ (Q.pull b).U c')ˣ) (θ.s (p, c'))).val
  have S : ∀ w, ∏ l, α (w l) = t * β w := fun w => by
    have e : resG Y (le_inf hp' hc' : _ ≤ (pw L D).U p ⊓ (Q.pull b).U c')
        (resG Y inf_le_left (∏ l, chartFn (a (w l)) p)) =
        resG Y (le_inf hp' hc' : _ ≤ (pw L D).U p ⊓ (Q.pull b).U c')
          ((@id (Γ(Y, (pw L D).U p ⊓ (Q.pull b).U c')ˣ) (θ.s (p, c'))).val *
            resG Y inf_le_right ((secPull (u w) b).f c')) :=
      congrArg _ (hm w (p, c'))
    rw [map_mul, resG_resG, resG_resG] at e
    refine (map_prod (resG Y hp') _ _).symm.trans (e.trans (congrArg (t * ·) ?_))
    exact (resG_resG _ _ _).trans rfl
  have hρ : ρ * β (fun _ => i) = β (oneLetter hk i j) := appLE_rootRatio_chart hk b j hi' hcb
  have e1 := prod_update_mul α (fun _ : Fin k => i) ⟨0, hk⟩ j
  have hP := S fun _ => i
  have uα : IsUnit (α i) := isUnit_resG_sec (a i) p
    (hi'.trans (preimage_rootChart_le hk b hD a θ hQ hL hm i)) hp'
  have uP : IsUnit (∏ _l : Fin k, α i) := by
    rw [Finset.prod_const]
    exact uα.pow _
  rw [map_mul, resG_appLE, resG_resG, resG_resG]
  change ρ * α i = α j
  refine uP.mul_left_cancel ?_
  calc (∏ _l : Fin k, α i) * (ρ * α i) = t * (ρ * β fun _ => i) * α i := by
        rw [hP]; ring
    _ = (∏ l, α (oneLetter hk i j l)) * α i := by rw [hρ, S]
    _ = _ := e1
end GlobalTheory.CompanionTheory.FormalAlg
