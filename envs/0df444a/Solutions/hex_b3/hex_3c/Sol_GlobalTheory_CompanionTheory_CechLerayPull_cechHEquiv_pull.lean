-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CechLerayPull.cechHEquiv_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:28:51.101843+00:00
-- url     : https://prove2.me/submissions/471d1a45-8b6b-45d4-8c2b-17fa59291c66

import Mathlib
import Definitions.hex_be.hex_03.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CechDifferentialPullback_Bridge
import Definitions.hex_60.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveResolutionLiftPushforward
import Definitions.hex_b7.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechH0PullCompatStatement
import Definitions.hex_e6.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechConnectingPullNaturalStatement
import Definitions.hex_ee.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechSheafCohomologyPullCompatStatement
import Definitions.hex_9f.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoverSystemCechPullNatural
import Theorems.hex_82.hex_69.Thm_GlobalTheory_CompanionTheory_CechLift_exists_injectiveSequence_lift
import Theorems.hex_87.hex_b8.Thm_GlobalTheory_T_cech_connecting_pull_natural
import Theorems.hex_7c.hex_bc.Thm_GlobalTheory_T_cech_h0_pull_compat
import Theorems.hex_68.hex_6c.Thm_GlobalTheory_T_cech_sheaf_cohomology_pull_compat
import Theorems.hex_e9.hex_e3.Thm_GroundTheory_Arith_SchemeCoh_injectiveSequence_shortExact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits GroundTheory.Arith.SchemeCoh GlobalTheory.SheafPull CrystallineSemistableComparison CrystallineSemistableComparison.Om CrystallineSemistableComparison.Om.Cech
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CechLerayPull
namespace GlobalTheory.CompanionTheory.CechLerayPull
theorem _root_.solution {X Y : TopCat.{0}} (f : X ⟶ Y) {BY : Opens Y → Prop}
    {GoodY : ∀ {κ : Type}, Opens Y → (κ → Opens Y) → Prop} {BX : Opens X → Prop}
    {GoodX : ∀ {κ : Type}, Opens X → (κ → Opens X) → Prop} (hCY : IsCoverSystem BY GoodY) (hCX : IsCoverSystem BX GoodX)
    {κ ι : Type} (V : κ → Opens Y) (hV : iSup V = ⊤) (hVB : ∀ {n : ℕ} (i : Fin (n + 1) → κ), BY (inter V i))
    (U : ι → Opens X) (hU : iSup U = ⊤) (hUB : ∀ {n : ℕ} (i : Fin (n + 1) → ι), BX (inter U i)) (τ : ι → κ)
    (hτ : ∀ i, U i ≤ (Opens.map f).obj (V (τ i))) : ∀ (n : ℕ) {G : AbSheaf Y} {G' : AbSheaf X}
    (hG : GoodAcyclic BY GoodY G) (hG' : GoodAcyclic BX GoodX G') (φ : G ⟶ (push f).obj G') (x : GroundTheory.Arith.SchemeCoh.cechH G.obj V n),
    (cechHEquiv hCX U hU hUB n G' hG' : GroundTheory.Arith.SchemeCoh.cechH G'.obj U n ≃+ Sheaf.H.{0} G' n) (cechPullH f φ.hom V U τ hτ n x) =
      hPull f φ n ((cechHEquiv hCY V hV hVB n G hG : GroundTheory.Arith.SchemeCoh.cechH G.obj V n ≃+ Sheaf.H.{0} G n) x)
  | 0, G, G', _, _, φ, x => GlobalTheory.T.cech_h0_pull_compat f V hV U hU τ hτ φ x
  | 1, G, G', hG, hG', φ, x => by
      obtain ⟨α, rfl⟩ := GlobalTheory.CompanionTheory.CechLift.exists_injectiveSequence_lift f φ
      exact GlobalTheory.T.cech_connecting_pull_natural f V hV U hU τ hτ (S := injectiveSequence G) (S' := injectiveSequence G')
        (injectiveSequence_shortExact G) (injectiveSequence_isCechShortExact hCY V hVB G hG)
        (injectiveSequence_cechAcyclic G V) (injectiveSequence_shortExact G')
        (injectiveSequence_isCechShortExact hCX U hUB G' hG') (injectiveSequence_cechAcyclic G' U) α x
  | m + 2, G, G', hG, hG', φ, x => by
      obtain ⟨α, rfl⟩ := GlobalTheory.CompanionTheory.CechLift.exists_injectiveSequence_lift f φ
      exact GlobalTheory.T.cech_sheaf_cohomology_pull_compat f V U τ hτ (S := injectiveSequence G) (S' := injectiveSequence G')
        (injectiveSequence_shortExact G) (injectiveSequence_isCechShortExact hCY V hVB G hG)
        (injectiveSequence_cechAcyclic G V) (injectiveSequence_shortExact G')
        (injectiveSequence_isCechShortExact hCX U hUB G' hG') (injectiveSequence_cechAcyclic G' U) α m _ _
        (fun y => solution f hCY hCX V hV hVB U hU hUB τ hτ (m + 1) _ _ α.τ₃ y) x
end GlobalTheory.CompanionTheory.CechLerayPull
