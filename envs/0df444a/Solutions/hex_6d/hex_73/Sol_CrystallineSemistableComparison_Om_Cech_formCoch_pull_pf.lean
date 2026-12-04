-- Prove2me | solution 1 for CrystallineSemistableComparison.Om.Cech.formCoch_pull_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:47:43.818896+00:00
-- url     : https://prove2.me/submissions/31104e39-4c41-414e-aee7-3c3fec663863

import Mathlib
import Definitions.hex_be.hex_03.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CechDifferentialPullback_Bridge
import Definitions.hex_b3.hex_df.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CechDifferentialPullback_FormCochPullPf
import Theorems.hex_63.hex_9c.Thm_GlobalTheory_HodgeCoh_omegaPull_toOmega
import Theorems.hex_95.hex_b0.Thm_GlobalTheory_QCoh_res_res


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open CrystallineSemistableComparison CrystallineSemistableComparison.Om CrystallineSemistableComparison.Om.Cech
open GroundTheory.Arith.SchemeCoh GlobalTheory.SheafPull
namespace CrystallineSemistableComparison.Om.Cech
theorem _root_.solution : ∀ {K : Type} [Field K] {X Y : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)}
    {p : Y ⟶ Spec (CommRingCat.of K)} {u : X ⟶ Y} (hu : u ≫ p = q) {κ ι : Type} (V : κ → Y.Opens) (U : ι → X.Opens)
    (τ : ι → κ) (hτ : ∀ i, U i ≤ u ⁻¹ᵁ V (τ i))
    (hle : ∀ {n : ℕ} (i : Fin (n + 1) → ι), Pb.capO U i ≤ u ⁻¹ᵁ Pb.capO V (τ ∘ i)) (a n : ℕ)
    (c : (Glob.formCos p V a).X n),
    pullCoch u.base (GlobalTheory.toAbSheafPush (GlobalTheory.HodgeCoh.omegaPull hu a)).hom V U τ hτ n (formCoch p V a n c) =
      formCoch q U a n (fun i => GlobalTheory.HodgeCoh.formRes q (hle i) a
        (GlobalTheory.HodgeCoh.formPull hu (Pb.capO V (τ ∘ i)) a (c (τ ∘ i)))) := by
  intro K _ X Y q p u hu κ ι V U τ hτ hle a n c
  funext i
  have key : ∀ (W : Y.Opens) (x : GlobalTheory.CechDR.OmU p W a),
      (GlobalTheory.toAbSheafPush (GlobalTheory.HodgeCoh.omegaPull hu a)).hom.app (op W) (toOm p a W x) =
        toOm q a (u ⁻¹ᵁ W) (GlobalTheory.HodgeCoh.formPull hu W a x) :=
    fun W x => GlobalTheory.HodgeCoh.omegaPull_toOmega hu a W x
  change res (modulesAb (GlobalTheory.HodgeCoh.Omega q a)).obj (inter_le_map u.base V U τ hτ i) ((GlobalTheory.toAbSheafPush (GlobalTheory.HodgeCoh.omegaPull hu a)).hom.app _
      (res (modulesAb (GlobalTheory.HodgeCoh.Omega p a)).obj (inter_le_capO V (τ ∘ i)) (toOm p a (Pb.capO V (τ ∘ i)) (c (τ ∘ i))))) =
    res (modulesAb (GlobalTheory.HodgeCoh.Omega q a)).obj (inter_le_capO U i) (toOm q a (Pb.capO U i)
      (GlobalTheory.HodgeCoh.formRes q (hle i) a (GlobalTheory.HodgeCoh.formPull hu (Pb.capO V (τ ∘ i)) a (c (τ ∘ i)))))
  have e1 := app_res_map u.base (GlobalTheory.toAbSheafPush (GlobalTheory.HodgeCoh.omegaPull hu a)).hom (inter_le_capO V (τ ∘ i))
    (toOm p a (Pb.capO V (τ ∘ i)) (c (τ ∘ i)))
  have e2 := key (Pb.capO V (τ ∘ i)) (c (τ ∘ i))
  have e3 := toOm_formRes q a (hle i) (GlobalTheory.HodgeCoh.formPull hu (Pb.capO V (τ ∘ i)) a (c (τ ∘ i)))
  refine (congrArg (res (modulesAb (GlobalTheory.HodgeCoh.Omega q a)).obj (inter_le_map u.base V U τ hτ i))
    (e1.trans (congrArg (res (modulesAb (GlobalTheory.HodgeCoh.Omega q a)).obj _) e2))).trans
      (Eq.trans ?_ (congrArg (res (modulesAb (GlobalTheory.HodgeCoh.Omega q a)).obj (inter_le_capO U i)) e3).symm)
  exact (res_res _ _ _ _).trans (res_res _ _ _ _).symm
end CrystallineSemistableComparison.Om.Cech
