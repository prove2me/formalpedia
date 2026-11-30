-- Prove2me | solution 1 for LevelTowerAlt.Bdd.isPsh_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:53:18.050135+00:00
-- url     : https://prove2.me/submissions/f9604bb3-4479-46f1-ab61-a796190c8569

import Mathlib
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_77.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_GlueCharts
import Definitions.hex_cc.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PhiISemipositive
import Definitions.hex_f6.hex_52.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PlurisubharmonicLocalStatement
import Definitions.hex_81.hex_be.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_LimsupAddTendsto
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_15.hex_29.Thm_ReciprocityTheory_AnForm_A_PshMean_isOpen_inter_preimage
import Theorems.hex_7b.hex_23.Thm_ReciprocityTheory_AnForm_A_isPsh_iff_isLeviPsh_thm
import Theorems.hex_d9.hex_5f.Thm_ReciprocityTheory_AnForm_A_mollifierInhabit_thm
import Theorems.hex_a0.hex_8f.Thm_ReciprocityTheory_AnForm_A_mollify_thm
import Theorems.hex_7e.hex_cd.Thm_ReciprocityTheory_AnForm_levi_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
open Filter Topology Metric Set
open ReciprocityTheory.AnForm.A (IsPsh coordDiv limsupExt molli shrink polyMax)
open LevelTowerAlt LevelTowerAlt.Bdd
namespace LevelTowerAlt.Bdd
theorem _root_.solution {m n : ℕ} {U : Set (Fin n → ℂ)} {V : Set (Fin m → ℂ)} (hU : IsOpen U) (hV : IsOpen V)
    {u : (Fin n → ℂ) → ℝ} (hc : ContinuousOn u U) (hu : IsPsh U u) {F : (Fin m → ℂ) → Fin n → ℂ}
    (hF : AnalyticOnNhd ℂ F V) (hFU : MapsTo F V U) : IsPsh V (fun v => u (F v)) := by
  have hcF : ContinuousOn (fun v => u (F v)) V := hc.comp hF.continuousOn hFU
  refine ⟨hcF.upperSemicontinuousOn, fun z w hd => ?_⟩
  have hl : Continuous fun ζ : ℂ => z + ζ • w := by fun_prop
  have hmaps : MapsTo (fun ζ : ℂ => z + ζ • w) (closedBall 0 1) V := fun ζ hζ => hd ζ (by simpa using hζ)
  have hint : CircleIntegrable (fun ζ : ℂ => u (F (z + ζ • w))) 0 1 :=
    ((hcF.comp hl.continuousOn hmaps).mono sphere_subset_closedBall).circleIntegrable zero_le_one
  refine ⟨hint, le_of_forall_pos_le_add fun η hη => ?_⟩
  have hK : IsCompact ((fun ζ : ℂ => F (z + ζ • w)) '' closedBall 0 1) :=
    (isCompact_closedBall 0 1).image_of_continuousOn (hF.continuousOn.comp hl.continuousOn hmaps)
  set Kc := (fun ζ : ℂ => F (z + ζ • w)) '' closedBall 0 1 with hKc
  obtain ⟨δ₀, hδ₀, hsub⟩ := hK.exists_cthickening_subset_open hU
    (by rintro _ ⟨ζ, hζ, rfl⟩; exact hFU (hmaps hζ))
  have huc := (hK.cthickening (r := δ₀)).uniformContinuousOn_of_continuous (hc.mono hsub)
  obtain ⟨δ, hδ, hδu⟩ := Metric.uniformContinuousOn_iff.1 huc η hη
  obtain ⟨ρ⟩ := ReciprocityTheory.AnForm.A.mollifierInhabit_thm n
  have hε : 0 < min δ₀ (δ / 2) := lt_min hδ₀ (half_pos hδ)
  set ε := min δ₀ (δ / 2) with hεd
  obtain ⟨ho, hsm, hp, hb⟩ := (ReciprocityTheory.AnForm.A.mollify_thm n ρ U u hU hu).1 ε hε
  have hball : ∀ x ∈ Kc, closedBall x ε ⊆ cthickening δ₀ Kc := fun x hx =>
    (closedBall_subset_closedBall (min_le_left _ _)).trans (closedBall_subset_cthickening hx δ₀)
  have hshr : ∀ x ∈ Kc, x ∈ shrink U ε := fun x hx => (hball x hx).trans hsub
  have hup : ∀ x ∈ Kc, molli ρ ε u x ≤ u x + η := fun x hx => by
    refine (hb x (hshr x hx)).2.trans (csSup_le ⟨_, x, mem_closedBall_self hε.le, rfl⟩ ?_)
    rintro _ ⟨y, hy, rfl⟩
    have h1 := hδu y (hball x hx hy) x (hball x hx (mem_closedBall_self hε.le))
      ((mem_closedBall.1 hy).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ)))
    rw [Real.dist_eq] at h1
    linarith [le_abs_self (u y - u x)]
  have hV' : IsOpen (V ∩ F ⁻¹' shrink U ε) := hF.continuousOn.isOpen_inter_preimage hV ho
  have h2 : ContDiffOn ℝ 2 (molli ρ ε u) (shrink U ε) := hsm.of_le (WithTop.coe_le_coe.mpr le_top)
  have hlevi := (ReciprocityTheory.AnForm.A.isPsh_iff_isLeviPsh_thm n _ _ ho h2).1 hp
  have hC : ContDiffOn ℝ 2 (molli ρ ε u ∘ F) (V ∩ F ⁻¹' shrink U ε) := fun v hv =>
    ((h2.contDiffAt (ho.mem_nhds hv.2)).comp v
      ((hF v hv.1).restrictScalars (𝕜 := ℝ)).contDiffAt).contDiffWithinAt
  have hP : IsPsh (V ∩ F ⁻¹' shrink U ε) (molli ρ ε u ∘ F) :=
    (ReciprocityTheory.AnForm.A.isPsh_iff_isLeviPsh_thm m _ _ hV' hC).2 ⟨hC, fun v hv a => by
      rw [ReciprocityTheory.AnForm.levi_comp a (hF v hv.1) (h2.contDiffAt (ho.mem_nhds hv.2))]
      exact hlevi.2 _ hv.2 _⟩
  obtain ⟨hi2, hle⟩ := hP.2 z w fun ζ hζ => ⟨hd ζ hζ, hshr _ ⟨ζ, by simpa using hζ, rfl⟩⟩
  have hz : F z ∈ Kc := ⟨0, mem_closedBall_self zero_le_one, by simp⟩
  have h3 := Real.circleAverage_mono hi2 (hint.add (circleIntegrable_const η 0 1)) fun ζ hζ =>
    hup _ ⟨ζ, sphere_subset_closedBall (by simpa using hζ), rfl⟩
  rw [Real.circleAverage_add hint (circleIntegrable_const η 0 1), Real.circleAverage_const] at h3
  exact ((hb _ (hshr _ hz)).1.trans hle).trans h3
end LevelTowerAlt.Bdd
