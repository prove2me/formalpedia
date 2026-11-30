-- Prove2me | solution 1 for GlobalTheory.ZH.TorsFrame.frameUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:23:26.08498+00:00
-- url     : https://prove2.me/submissions/72c37a14-dd5b-43a7-91b4-265f2975e558

import Mathlib
import Definitions.hex_a8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_LocTheta
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_7a.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FrameUnit
import Definitions.hex_02.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionFrameIsUnitAlongSection
import Theorems.hex_b0.hex_e5.Thm_GlobalTheory_ZH_TorsFrame_valF_mul_inv
import Theorems.hex_87.hex_cf.Thm_GlobalTheory_ZH_TorsFrame_comp_mulA
import Theorems.hex_e6.hex_82.Thm_GlobalTheory_ZH_TorsFrame_one_left
import Theorems.hex_20.hex_8a.Thm_GlobalTheory_ZH_TorsFrame_mulA_comm
import Theorems.hex_4b.hex_0a.Thm_GlobalTheory_ZH_TorsFrame_eSec_comm
import Theorems.hex_0f.hex_75.Thm_GlobalTheory_ZH_TorsFrame_valF_comp_mem
import Theorems.hex_a9.hex_9c.Thm_GlobalTheory_ZH_TorsFrame_mem_O_of_pow
import Theorems.hex_20.hex_4c.Thm_GlobalTheory_ZH_TorsFrame_frame_val
import Theorems.hex_82.hex_e4.Thm_GlobalTheory_ZH_RatModel_IsHom_div
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback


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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZH ReciprocityTheory.ChartRestriction.G.Out Classical
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.TorsFrame
open GlobalTheory.Points
namespace GlobalTheory.ZH.TorsFrame
theorem _root_.solution : ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [ArithBase o Ω] (S : ThetaSys o Ω) (ρ : S.Real) (M : RatModel o Ω) (U₀ : M.Z.Opens) (Q : ZHPre ρ M U₀), S.Over₀ M U₀ → (∀ (α : LB.Gen (LB.LinComb ρ.P.L (K := Fin 2) ![𝟙 ρ.P.A.left, (mulA ρ.P.A (S.r * S.N)).left] ![(((S.r * S.N) : ℕ) : ℤ) ^ 2, -1])), α.IsGen → IsNormMul ρ.P.A ρ.P.L ρ.rig (S.r * S.N) α → ∃ κ, κ.IsGen ∧ Q.MulRel (S.r * S.N) α κ) → ∀ (a : S.Gam) (W : M.Z.Opens) (h : W.toScheme ⟶ Q.G.left) (w : W.toScheme), Q.ExtPt a W h → Q.FrameUnit a W h w := by
  intro o Ω _ _ _ _ S ρ M U₀ Q hO hκ a W h w hE jP jL x' e hw hx1 hx2 hjP he
  obtain ⟨hpn, -, α, hα, hN, hc⟩ := ρ.fr_tors a
  obtain ⟨κ, -, hR⟩ := hκ α hα hN
  have npos : 0 < (S.r * S.N) ^ 2 := pow_pos (Nat.mul_pos S.r_pos (lt_of_lt_of_le two_pos S.N_ge)) 2
  generalize S.r * S.N = n at hpn α hα hN hc κ hR npos
  clear hκ
  set y : Sp Ω ⟶ Sp S.R := spMap S.R.val.toRingHom with hy
  obtain ⟨jP', hjP', hF⟩ := frame_val ρ.P ρ.rig n (ρ.pt a) hpn (ρ.fr a) α hc y jP (hx2 ▸ hjP)
  have hWne : (W : Set M.Z).Nonempty := ⟨w.1, w.2⟩
  let x : Sp Ω ⟶ W.toScheme := IsOpenImmersion.lift W.ι M.pt (by
    rw [Scheme.Opens.range_ι]; exact (top_le_preimage_iff _ _).1 (M.top_le_preimage_pt hWne))
  have hx : x ≫ W.ι = M.pt := IsOpenImmersion.lift_fac _ _ _
  have hxh : x ≫ h = x' ≫ Q.φ := hE.2 x x' hx hx1 hx2
  have s1 : (x' ≫ pullback.snd _ _) ≫ U₀.ι = M.pt := by
    rw [← hx1, Q.cart.1.w]; exact Category.assoc _ _ _
  have s2 : (x' ≫ pullback.snd _ _) ≫ Q.u₀ = y := Q.u₀_gen _ s1
  have hb := isGrpPullback_pullback ρ.P.A Q.u₀
  let g' : Sp Ω ⟶ pullback ρ.P.A.hom Q.u₀ := x' ≫ (mulA ((Over.pullback Q.u₀).obj ρ.P.A) n).left
  have g1 : g' ≫ pullback.fst _ _ = x' ≫ pullback.fst _ _ ≫ (mulA ρ.P.A n).left :=
    (Category.assoc _ _ _).trans (congrArg (x' ≫ ·) (mulA_comm hb n))
  have g2 : g' ≫ pullback.snd _ _ = x' ≫ pullback.snd _ _ :=
    (Category.assoc _ _ _).trans (congrArg (x' ≫ ·) (Over.w (mulA ((Over.pullback Q.u₀).obj ρ.P.A) n)))
  have g3 : g' ≫ pullback.fst _ _ = y ≫ eSec ρ.P.A := by
    rw [g1, ← Category.assoc, hx2, Category.assoc]
    refine congrArg (y ≫ ·) ((comp_mulA _ n).trans ?_)
    rw [hpn, one_left]; exact Category.id_comp _
  have g4 : g' = (x' ≫ pullback.snd _ _) ≫ eSec ((Over.pullback Q.u₀).obj ρ.P.A) := by
    apply pullback.hom_ext
    · rw [g3, ← s2]
      exact (Category.assoc _ _ _).trans ((congrArg ((x' ≫ pullback.snd _ _) ≫ ·) (eSec_comm hb).symm).trans
        (Category.assoc _ _ _).symm)
    · rw [g2]
      exact (Category.comp_id _).symm.trans ((congrArg ((x' ≫ pullback.snd _ _) ≫ ·)
        (Over.w η[(Over.pullback Q.u₀).obj ρ.P.A]).symm).trans (Category.assoc _ _ _).symm)
  have g5 : g' ≫ Q.φ = M.pt ≫ eSec Q.G := by
    have e1 := eSec_comm Q.cart
    rw [g4, ← s1]
    exact (Category.assoc _ _ _).trans ((congrArg ((x' ≫ pullback.snd _ _) ≫ ·) e1).trans
        (Category.assoc _ _ _).symm)
  have g6 : g' ≫ Q.φ = x' ≫ Q.φ ≫ (mulA Q.G n).left :=
    (Category.assoc _ _ _).trans (congrArg (x' ≫ ·) (mulA_comm Q.cart n))
  have hdom : IsDominant x := by
    have : IsDominant (x ≫ W.ι) := hx ▸ M.isDominant_pt
    exact ⟨W.ι.isOpenEmbedding.isInducing.dense_iff.2 fun p => by
      rw [← Set.range_comp]; exact this.1 _⟩
  have hsep : IsSeparated Q.G.hom := Q.semi.separated
  have hmul : h ≫ (mulA Q.G n).left = W.ι ≫ eSec Q.G := by
    refine ext_of_isDominant_of_isSeparated Q.G.hom ?_ x ?_
    · rw [Category.assoc, Over.w, hE.1, Category.assoc]
      exact ((congrArg (W.ι ≫ ·) (Over.w η[Q.G])).trans (Category.comp_id _)).symm
    · rw [← Category.assoc, hxh, Category.assoc, ← g6, g5, ← hx, Category.assoc]
  obtain ⟨jL', hjL'⟩ : ∃ j, eSec Q.G (W.ι w) ∈ Q.L.L.U j :=
    TopologicalSpace.Opens.mem_iSup.1 (Q.L.isLB.cover.ge trivial)
  have k1 : h w ∈ LB.wchart Q.L.L ![𝟙 Q.G.left, (mulA Q.G n).left] ![jL, jL'] := Set.mem_iInter.2 fun k => by
    fin_cases k
    · exact hw
    · show (h ≫ (mulA Q.G n).left) w ∈ Q.L.L.U jL'
      rw [hmul]; exact hjL'
  have k2 : W.ι w ∈ LB.wchart Q.L.L (fun _ : PUnit => eSec Q.G) (fun _ => jL') := Set.mem_iInter.2 fun _ => hjL'
  obtain ⟨a1, b1⟩ := valF_comp_mem h x hx w k1
  obtain ⟨a2, b2⟩ := valF_comp_mem W.ι x hx w k2
  rw [hxh] at a1 b1
  rw [hx] at a2 b2
  have r1 : Set.range (x' ≫ Q.φ) ⊆ Q.L.L.U jL := by
    rintro _ ⟨p, rfl⟩; exact Set.mem_iInter.1 (a1 (x := p) trivial) 0
  have r2 : Set.range (g' ≫ Q.φ) ⊆ Q.L.L.U jL' := by
    rw [g5]; rintro _ ⟨p, rfl⟩; exact Set.mem_iInter.1 (a2 (x := p) trivial) PUnit.unit
  have r3 : Set.range (g' ≫ pullback.fst ρ.P.A.hom Q.u₀) ⊆ ρ.P.L.U jP' := g3 ▸ hjP'
  have E1 := hR Ω x' g' jP jP' jL jL' g1 g2 hjP r1 r3 r2
  have E2 := Q.w_rig Ω g' M.pt y jP' jL' g5 g3 r3 r2
  have a3 : ⊤ ≤ x' ⁻¹ᵁ (LB.div (ρ.P.L.pull (pullback.fst ρ.P.A.hom Q.u₀)) (Q.L.L.pull Q.φ)).U
      (fun _ => jP, fun _ => jL) := fun p _ =>
    ⟨Set.mem_iInter.2 fun _ => hjP ⟨p, rfl⟩, Set.mem_iInter.2 fun _ => r1 ⟨p, rfl⟩⟩
  have u3 := left_ne_zero_of_mul_eq_one (valF_mul_inv x' a3 (Q.w.s (fun _ => jP, fun _ => jL)))
  have u1 := valF_mul_inv _ a1 (κ.s ![jL, jL'])
  have u2 := valF_mul_inv _ a2 (Q.L.rig.s fun _ => jL')
  have key : e ^ (n ^ 2) = valF (x' ≫ Q.φ) _ (κ.s ![jL, jL']).val * valF M.pt _ (Q.L.rig.s fun _ => jL').val := by
    rw [he, div_pow, div_eq_iff (pow_ne_zero _ u3), hF, ← hx2, E2, ← _root_.mul_assoc, E1]
    ring
  have k3 : e ^ (n ^ 2) * (valF (x' ≫ Q.φ) _ (κ.s ![jL, jL'])⁻¹.val *
      valF M.pt _ (Q.L.rig.s fun _ => jL')⁻¹.val) = 1 := by
    rw [key, _root_.mul_mul_mul_comm]
    exact (congrArg₂ (· * ·) u1 u2).trans (_root_.mul_one 1)
  refine ⟨fun h0 => ?_, mem_O_of_pow hO.normal npos ?_, mem_O_of_pow hO.normal npos ?_⟩
  · rw [h0, zero_pow npos.ne', zero_mul] at k3
    exact zero_ne_one k3
  · rw [key]; exact mul_mem (b1 _) (b2 _)
  · rw [inv_pow, ← eq_inv_of_mul_eq_one_right k3]; exact mul_mem (b1 _) (b2 _)
end GlobalTheory.ZH.TorsFrame
