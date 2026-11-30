-- Prove2me | solution 1 for GlobalTheory.JetVal.isValueAt_jet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:43:32.786385+00:00
-- url     : https://prove2.me/submissions/54f96f33-8a0c-4b97-9da4-e40125a02461

import Mathlib
import Definitions.hex_86.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ThConst
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_63.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsHolFamPullbackLiftOfCommonBase
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_9d.hex_15.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsValueAtJetPointCmFrameSection
import Theorems.hex_e5.hex_4b.Thm_GlobalTheory_JetVal_jet_pt_eq
import Theorems.hex_25.hex_42.Thm_GlobalTheory_JetVal_gs_appLE_top
import Theorems.hex_35.hex_7b.Thm_GlobalTheory_JetVal_lftJ_snd
import Theorems.hex_24.hex_15.Thm_GlobalTheory_JetVal_lftJ_fst
import Theorems.hex_9d.hex_9c.Thm_GlobalTheory_JetVal_lftJ_eq
import Theorems.hex_8a.hex_1c.Thm_ReciprocityTheory_AnForm_Osgood_osgood
import Theorems.hex_e3.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_jetPt_appLE
import Theorems.hex_32.hex_54.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_jetPt_closedPoint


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
open GlobalTheory GlobalTheory.JetVal
open AlgebraicGeometry CategoryTheory Opposite Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.AnVal
open ReciprocityTheory.ChartRestriction.G.TB.ValAt
open scoped ContDiff
attribute [local instance] Over.cartesianMonoidalCategory
variable {X : Scheme.{0}} {G : Over X} [GrpObj G] (L : LB G.left) {x0 : Sp ℂ ⟶ X} {g : ℕ}
variable (e : (Fin g → ℂ) → (Sp ℂ ⟶ G.left)) (hol : IsHolFam e) (he : ∀ z, e z ≫ G.hom = x0)
namespace GlobalTheory.JetVal
theorem _root_.solution (holP : IsHolFam (lftJ e he)) (m k : ℕ)
    (F : LB.Sec (LPow G L (k : ℤ) (Over.mk x0)))
    (F' : LB.Sec (LPow G L (k : ℤ) (overAt x0 (Jet ℂ (Fin 1 × Fin g) m))))
    (hF' : IsPullSec G L (k : ℤ) (jB m ▷ G) (whiskerRight_snd _ _) F F')
    (θF : (Fin g → ℂ) → ℂ) (fr : L.ι → (Fin g → ℂ) → ℂ)
    (hfr : ∀ j, DifferentiableOn ℂ (fr j) {z | ⊤ ≤ e z ⁻¹ᵁ L.U j})
    (hfr0 : ∀ j z, ⊤ ≤ e z ⁻¹ᵁ L.U j → fr j z ≠ 0)
    (hrd : ∀ j z (pt : Sp ℂ ⟶ (Over.mk x0 ⊗ G).left), pt ≫ (snd (Over.mk x0) G).left = e z →
      pt ≫ (fst (Over.mk x0) G).left = 𝟙 (Sp ℂ) → ⊤ ≤ e z ⁻¹ᵁ L.U j →
      valAt' pt ((LPow G L (k : ℤ) (Over.mk x0)).U (fun _ => j)) (F.f (fun _ => j)) = θF z * fr j z ^ (k : ℤ))
    (τ : LB.Gen (LB.LinComb L (Y := (overAt x0 (Jet ℂ (Fin 1 × Fin g) m)).left) (K := Fin 1)
      (fun _ => (xJ e hol he m).left) (fun _ => (k : ℤ))))
    (hτ : ∀ (j : Fin 1 → L.ι) (h : ⊤ ≤ LB.wchart L (fun _ : Fin 1 => (xJ e hol he m).left) j),
      ((overAt x0 (Jet ℂ (Fin 1 × Fin g) m)).left.presheaf.map (homOfLE h).op).hom (τ.s j).val =
        toΓ _ (jetOf m (fun z => fr (j 0) z ^ k))) :
    IsValueAt G L (k : ℤ) F' (xJ e hol he m) τ (toΓ _ (jetOf m θF)) := by
  intro j
  obtain ⟨j0, rfl⟩ : ∃ j0, j = fun _ => j0 := ⟨j 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
  refine fn_ext fun x hx => ?_
  let Φ := (ptSecT G (xJ e hol he m)).left
  let Ψ := (jB (x0 := x0) (g := g) m ▷ G).left
  let U := (LPow G L (k : ℤ) (Over.mk x0)).U (fun _ => j0)
  have key : Φ ≫ Ψ = jetPt (lftJ e he) holP m := lftJ_eq e hol he holP m
  have hW : ⊤ ≤ LB.wchart L (fun _ : Fin 1 => (xJ e hol he m).left) (fun _ => j0) := fun p _ => by
    have e1 := jet_pt_eq (K := ℂ) (σ := Fin 1 × Fin g) (m := m) p
    have e2 := jet_pt_eq (K := ℂ) (σ := Fin 1 × Fin g) (m := m) x
    rw [e1, ← e2]
    exact hx
  have hmem1 : ∀ p, Φ p ∈ (LPow G L (k : ℤ) (overAt x0 (Jet ℂ (Fin 1 × Fin g) m))).U (fun _ => j0) := fun p =>
    val_le G L (xJ e hol he m) (fun _ => j0) (hW (show p ∈ (⊤ : (Sp (Jet ℂ (Fin 1 × Fin g) m)).Opens) from trivial))
  have hmem : ∀ p, Ψ (Φ p) ∈ U := fun p =>
    chart_le_res G L (T := Over.mk x0) (T' := overAt x0 (Jet ℂ (Fin 1 × Fin g) m)) (jB (x0 := x0) (g := g) m ▷ G)
      (whiskerRight_snd _ _) (k : ℤ) (fun _ => j0) (hmem1 p)
  have hU' : ⊤ ≤ jetPt (lftJ e he) holP m ⁻¹ᵁ U := fun p _ => by
    have h2 := hmem p
    rw [← Scheme.Hom.comp_apply, key] at h2
    exact h2
  have hU : lftJ e he 0 cpt ∈ U := by
    have h3 : jetPt (lftJ e he) holP m (IsLocalRing.closedPoint _) ∈ U := hU' trivial
    rwa [jetPt_closedPoint] at h3
  have hU0 : e 0 cpt ∈ L.U j0 := by
    have h4 : (snd (Over.mk x0) G).left (lftJ e he 0 cpt) ∈ L.U j0 := Set.mem_iInter.1 hU 0
    rwa [← Scheme.Hom.comp_apply, lftJ_snd] at h4

  have heq : ∀ᶠ z in nhds 0, valAt' (lftJ e he z) U (F.f (fun _ => j0)) = θF z * fr j0 z ^ k :=
    (eventually_mem e hol hU0).mono fun z hz => by
      rw [hrd j0 z (lftJ e he z) (lftJ_snd e he z) (lftJ_fst e he z) hz, zpow_natCast]
  have hval : ContDiffAt ℂ ω (fun z => valAt' (lftJ e he z) U (F.f (fun _ => j0))) 0 :=
    contDiffAt_val (lftJ e he) holP hU _
  have hfrA : ContDiffAt ℂ ω (fr j0) 0 :=
    (ReciprocityTheory.AnForm.Osgood.osgood g {z | ⊤ ≤ e z ⁻¹ᵁ L.U j0} (fr j0) (hol (L.U j0) 0).1 (hfr j0) 0
      (top_le_of_mem hU0)).contDiffAt
  have hfrk : ContDiffAt ℂ ω (fun z => fr j0 z ^ k) 0 := hfrA.pow k
  have hθ : ContDiffAt ℂ ω θF 0 := by
    refine (hval.div hfrk (pow_ne_zero _ (hfr0 j0 0 (top_le_of_mem hU0)))).congr_of_eventuallyEq ?_
    filter_upwards [heq, eventually_mem e hol hU0] with z hz hz'
    exact eq_div_of_mul_eq (pow_ne_zero _ (hfr0 j0 z hz')) hz.symm
  have hjet : jetOf m (fun z => valAt' (lftJ e he z) U (F.f (fun _ => j0))) =
      jetOf m θF * jetOf m (fun z => fr j0 z ^ k) := by
    rw [jetOf_congr m heq]
    exact jetOf_mul m hθ hfrk

  have s1 : gs (𝟙 (overAt x0 (Jet ℂ (Fin 1 × Fin g) m)).left) x
      (LB.wchart L (fun _ : Fin 1 => (xJ e hol he m).left) (fun _ => j0))
      ((((overAt x0 (Jet ℂ (Fin 1 × Fin g) m)).left).presheaf.map
        (homOfLE (val_le G L (xJ e hol he m) (fun _ => j0))).op).hom
          (((ptSecT G (xJ e hol he m)).left.app _).hom (F'.f (fun _ => j0)))) =
      gs Φ x ((LPow G L (k : ℤ) (overAt x0 (Jet ℂ (Fin 1 × Fin g) m))).U (fun _ => j0)) (F'.f (fun _ => j0)) :=
    (gs_res (𝟙 _) x (val_le G L (xJ e hol he m) (fun _ => j0)) hx _).trans
      ((gs_pull (𝟙 _) Φ x _ (hmem1 x) _).trans (by rw [Category.id_comp]))
  have s2 : gs Φ x ((LPow G L (k : ℤ) (overAt x0 (Jet ℂ (Fin 1 × Fin g) m))).U (fun _ => j0)) (F'.f (fun _ => j0)) =
      gs (Φ ≫ Ψ) x U (F.f (fun _ => j0)) := by
    rw [hF' (fun _ => j0)]
    exact (gs_res Φ x (chart_le_res G L (T := Over.mk x0) (T' := overAt x0 (Jet ℂ (Fin 1 × Fin g) m))
        (jB (x0 := x0) (g := g) m ▷ G) (whiskerRight_snd _ _) (k : ℤ) (fun _ => j0)) (hmem1 x) _).trans
      (gs_pull Φ Ψ x U (hmem x) _)
  have s3 : gs (Φ ≫ Ψ) x U (F.f (fun _ => j0)) = gs (𝟙 (overAt x0 (Jet ℂ (Fin 1 × Fin g) m)).left) x ⊤
      (toΓ _ (jetOf m θF * jetOf m (fun z => fr j0 z ^ k))) := by
    rw [key, gs_appLE_top _ x U hU', jetPt_appLE (lftJ e he) holP m U hU hU', CommRingCat.comp_apply, jetψ_apply,
      ← hjet]
    rfl

  have r1 : gs (𝟙 (overAt x0 (Jet ℂ (Fin 1 × Fin g) m)).left) x
      (LB.wchart L (fun _ : Fin 1 => (xJ e hol he m).left) (fun _ => j0))
      ((((overAt x0 (Jet ℂ (Fin 1 × Fin g) m)).left).presheaf.map (homOfLE le_top).op).hom
          (toΓ _ (jetOf m θF)) * (τ.s (fun _ => j0)).val) =
      gs (𝟙 (overAt x0 (Jet ℂ (Fin 1 × Fin g) m)).left) x ⊤
        (toΓ _ (jetOf m θF * jetOf m (fun z => fr j0 z ^ k))) := by
    refine (gs_mul (𝟙 _) x _ hx _ _).trans ?_
    refine (congrArg₂ (· * ·) (gs_res (𝟙 _) x le_top hx _)
      ((gs_res (𝟙 _) x hW trivial (τ.s (fun _ => j0)).val).symm.trans
        (congrArg (gs (𝟙 (overAt x0 (Jet ℂ (Fin 1 × Fin g) m)).left) x ⊤) (hτ _ hW)))).trans ?_
    rw [← gs_mul (𝟙 _) x ⊤ trivial, ← map_mul]
  exact (s1.trans (s2.trans s3)).trans r1.symm
end GlobalTheory.JetVal
