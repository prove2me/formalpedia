-- Prove2me | solution 1 for GlobalTheory.TorsFrameInt.torsFrame_pow_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:26:55.468133+00:00
-- url     : https://prove2.me/submissions/8ca5b8a2-50db-4110-b9c4-638e1e2f07cd

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_ad.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_GenMove
import Definitions.hex_02.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UnitThetaConstantsGenerateIntegralTorsionImports
import Definitions.hex_32.hex_22.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueGeneratorExtendDiscreteValuationRing
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_6e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionFramePowEqIntegralGenerator
import Theorems.hex_6f.hex_64.Thm_GlobalTheory_TorsFrameInt_toStk_surjective
import Theorems.hex_38.hex_63.Thm_GlobalTheory_TorsFrameInt_mem_intU
import Theorems.hex_5f.hex_d8.Thm_GlobalTheory_TorsFrameInt_left_mulA
import Theorems.hex_ef.hex_b4.Thm_GlobalTheory_TorsFrameInt_mulA_comm
import Theorems.hex_fa.hex_f4.Thm_GlobalTheory_TorsFrameInt_one_comm
import Theorems.hex_ea.hex_f2.Thm_GlobalTheory_TorsFrameInt_one_mulA
import Theorems.hex_f1.hex_b9.Thm_GlobalTheory_TorsFrameInt_frame_values
import Theorems.hex_06.hex_ea.Thm_GlobalTheory_TorsFrameInt_core
import Theorems.hex_12.hex_2e.Thm_GlobalTheory_grpObj_geometricallyIntegral_of_smooth
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_13.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_good
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_a9.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_toStkA_injective
import Theorems.hex_c5.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_toStkA_valR
import Theorems.hex_84.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.TorsFrameInt
namespace GlobalTheory.TorsFrameInt
theorem _root_.solution : ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (G : Over (Sp V)) [GrpObj G] [IsCommMonObj G], IsSemiAbelian G → ∀ (M : RigLB G) (B : Scheme.{0}) (P : PolAV B) (rig : LB.Gen (P.L.pull (eSec P.A))), rig.IsGen → ∀ (t : Sp (FractionRing V) ⟶ B) (ψ : pullback G.hom (jK V) ⟶ P.A.left), IsGrpPullback ((Over.pullback (jK V)).obj G) P.A t ψ → ∀ (w : LB.Iso (M.L.pull (pullback.fst G.hom (jK V))) (P.L.pull ψ)), w.IsGen → ∀ n : ℕ, ∃ lam : FractionRing V, lam ≠ 0 ∧ ∀ (z : baseOver B ⟶ P.A) (τ : LB.Gen (LB.LinComb P.L (Y := (baseOver B).left) (K := Fin 1) (fun _ => z.left) (fun _ => 1))), IsTorsFrame P rig n z τ → ∀ (h : baseOver (Sp V) ⟶ G) (x : Sp (FractionRing V) ⟶ pullback G.hom (jK V)), x ≫ pullback.fst G.hom (jK V) = jK V ≫ h.left → x ≫ pullback.snd G.hom (jK V) = 𝟙 _ → x ≫ ψ = t ≫ z.left → ∀ (i : M.L.ι) (k : P.L.ι), ⊤ ≤ h.left ⁻¹ᵁ M.L.U i → ⊤ ≤ (x ≫ ψ) ⁻¹ᵁ P.L.U k → ∃ v : Vˣ, valR (X := (baseOver B).left) t _ (τ.s (fun _ => k)).val ^ (n ^ 2) = (lam * valR x _ (w.s (fun _ => k, fun _ => i)).val) ^ (n ^ 2) * algebraMap V (FractionRing V) v := by
  intro V _ _ _ G _ _ hG M B P rig hrig t ψ gp w hw n
  have := hG.smooth
  have := hG.geomConnected
  have := hG.separated
  have gq := isGrpPullback_pullback G (jK V)
  let eK : Sp (FractionRing V) ⟶ pullback G.hom (jK V) := η[(Over.pullback (jK V)).obj G].left
  have h₃ : eK ≫ ψ = t ≫ eSec P.A := one_comm gp
  have h₂ : eK ≫ pullback.snd G.hom (jK V) = 𝟙 _ := Over.w η[(Over.pullback (jK V)).obj G]
  obtain ⟨l, H⟩ := core P.isLB M.isLB G.hom (eSec G) hG.smooth (GlobalTheory.grpObj_geometricallyIntegral_of_smooth _ G)
    (Over.w η[G]) eK (one_comm gq) h₂ (eSec P.A) t ψ h₃ (mulA G n).left (mulA ((Over.pullback (jK V)).obj G) n).left
    (mulA P.A n).left (Over.w _) (mulA_comm gp n) (mulA_comm gq n) (one_mulA n) (one_mulA n) w hw rig hrig M.rig
    M.rigGen ((n : ℤ) ^ 2)
  obtain ⟨lam, hl⟩ := toStk_surjective (cpt (FractionRing V)) l.val
  refine ⟨lam, fun q => ?_, fun z τ hτ h x x₁ x₂ x₃ i k hi hk => ?_⟩
  · rw [q, map_zero] at hl
    exact Units.ne_zero _ hl.symm
  obtain ⟨α, hα, hv⟩ := frame_values P hτ
  obtain ⟨J, hJ, hJk⟩ := exists_good P.L P.isLB (cpt (FractionRing V)) (K := PUnit) (fun _ => x ≫ ψ) (fun _ => k)
    (fun _ _ _ => rfl) (fun _ => hk trivial)
  have e₀ : J (x ≫ ψ) = k := hJk PUnit.unit
  obtain ⟨a₁, a₂⟩ := hv _ t _ J hJ
  have xn : x ≫ (mulA ((Over.pullback (jK V)).obj G) n).left = eK := by
    refine gp.1.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (x ≫ ·) (mulA_comm gp n)).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) x₃).trans ((Category.assoc _ _ _).trans ?_))
      refine (congrArg (t ≫ ·) ((left_mulA z n).trans ?_)).trans h₃.symm
      rw [hτ.1]
      exact Category.id_comp _
    · exact (Category.assoc _ _ _).trans ((congrArg (x ≫ ·) (Over.w _)).trans (x₂.trans h₂.symm))
  obtain ⟨u, hu, e⟩ := H α hα h.left x (Over.w h) x₁ x₂ xn i hi J hJ _ a₁ (by rw [x₃]; exact a₂)
  obtain ⟨v, hv⟩ := mem_intU.1 hu
  refine ⟨v, toStkA_injective ?_⟩
  have m₁ : ⊤ ≤ t ⁻¹ᵁ LB.wchart P.L (fun _ : Fin 1 => z.left) (fun _ => k) := fun y hy => Set.mem_iInter.2 fun _ => by
    have := hk hy
    rw [x₃] at this; exact this
  have m₂ : ⊤ ≤ x ⁻¹ᵁ ((P.L.pull ψ).U (fun _ => k) ⊓ (M.L.pull (pullback.fst G.hom (jK V))).U (fun _ => i)) :=
    fun y hy => ⟨mem_pull.2 (hk hy), mem_pull.2 (by
      have : (jK V ≫ h.left) y ∈ M.L.U i := hi (show jK V y ∈ (⊤ : (Sp V).Opens) from trivial)
      rw [← x₁] at this; exact this)⟩
  have s₁ := toStkA_valR t _ (cpt _) m₁ (τ.s fun _ => k)
  have s₂ := toStkA_valR x _ (cpt _) m₂ (w.s (fun _ => k, fun _ => i))
  rw [val_of τ t _ J (fun _ => k) (fun _ => by rw [← e₀, x₃]), e₀, ← Nat.cast_pow, zpow_natCast, zpow_natCast] at e
  rw [map_mul, map_pow, map_pow, map_mul, hv]
  refine (congrArg (· ^ (n ^ 2)) s₁).trans ((congrArg Units.val e).trans ?_)
  exact congrArg (· ^ (n ^ 2) * u.val) (congrArg₂ (· * ·) hl s₂).symm
end GlobalTheory.TorsFrameInt
