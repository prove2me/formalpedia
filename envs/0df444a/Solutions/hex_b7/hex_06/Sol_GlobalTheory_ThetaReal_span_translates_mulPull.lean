-- Prove2me | solution 1 for GlobalTheory.ThetaReal.span_translates_mulPull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:33:25.451269+00:00
-- url     : https://prove2.me/submissions/3fd83561-4391-4ffb-8fa5-844bd100d34f

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_17.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_RigGen
import Definitions.hex_7e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnivBasis
import Definitions.hex_b7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecMInvariantEqBotOrUnivAtGeometricPoint
import Definitions.hex_a3.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ThetaGrpActsLinearly
import Definitions.hex_20.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SpanTranslatesMultiplicationPullbackTheta
import Theorems.hex_11.hex_7e.Thm_GlobalTheory_VVRank_exists_geomPoint
import Theorems.hex_17.hex_a4.Thm_GlobalTheory_VVRank_exists_theta_pull
import Theorems.hex_07.hex_78.Thm_GlobalTheory_VVRank_exists_twist_pull
import Theorems.hex_05.hex_9b.Thm_GlobalTheory_VVRank_functional_mem_of_span
import Theorems.hex_79.hex_06.Thm_GlobalTheory_VVRank_mulT_comm
import Theorems.hex_b5.hex_41.Thm_GlobalTheory_VVRank_natCast_ne_zero
import Theorems.hex_46.hex_44.Thm_GlobalTheory_VVRank_ofSec_eq_zero_of_twist
import Theorems.hex_74.hex_42.Thm_GlobalTheory_VVRank_pullM_id
import Theorems.hex_0a.hex_e1.Thm_GlobalTheory_VVRank_span_eq_top_of_functionals
import Theorems.hex_87.hex_d1.Thm_GlobalTheory_VVRank_span_translates_eq_top
import Theorems.hex_70.hex_52.Thm_GlobalTheory_VVRank_surjective_mulT
import Theorems.hex_fa.hex_9e.Thm_GlobalTheory_forall_geometricallyIntegral_of_smooth_of_geometricallyConnected
import Theorems.hex_23.hex_a6.Thm_GlobalTheory_secM_invariant_eq_bot_or_univ_at_geometric_point
import Theorems.hex_04.hex_af.Thm_GlobalTheory_thetaGrp_acts_linearly
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_e7.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_genPull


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
open GlobalTheory.ThetaReal
open GlobalTheory GlobalTheory.ThetaReal
open GlobalTheory.VVRank
namespace GlobalTheory.ThetaReal
theorem _root_.solution : Laws → ∀ (S : Scheme.{0}) [IsLocallyNoetherian S] [IsAffine S] (P : PolAV S) (m N : ℕ), N = m ^ 2 → 1 ≤ m → IsUnit (m : Γ(S, ⊤)) → ∀ (th : LB.Sec (LPow P.A P.L 1 (baseOver S))), UnivBasis P 1 (fun _ : Fin 1 => SecM.ofSec P.A th) → ∀ (κ : Type) [Fintype κ] (b : κ → SecM P.A P.L N (baseOver S)), UnivBasis P N b → ∀ (α : LB.Gen (LB.LinComb P.L (K := Fin 2) ![(snd (baseOver S) P.A).left, (snd (baseOver S) P.A ^ m).left] ![(N : ℤ), -1])), α.IsGen → ∀ s₀ : LB.Sec (LPow P.A P.L N (baseOver S)), IsTwistPull P.A P.L (mulT P.A _ m) (snd _ P.A ^ m) (lift_snd _ _) N 1 α th s₀ → ∀ (I : Type) (U : I → ThetaGrp P.A P.L N (baseOver S)) (t : I → LB.Sec (LPow P.A P.L N (baseOver S))), (∀ (K : Type) [Field K] [IsAlgClosed K] (x : Sp K ⟶ S) (z : Over.mk x ⟶ P.A), z ^ N = 1 → ∃ i, (Over.homMk x (by simp) : Over.mk x ⟶ baseOver S) ≫ (U i).pt = z) → (∀ i, IsActOf P.A P.L N (U i) s₀ (t i)) → Submodule.span Γ((baseOver S).left, ⊤) (Set.range fun i => (SecM.ofSec P.A (t i) : SecM P.A P.L N (baseOver S))) = ⊤ := by
  intro hL S _ _ P m N hN hm hunit th hth κ _ b₀ hb₀ α hα s₁ hs₁ I U t hU ht
  subst hN
  have hm0 : m ≠ 0 := by omega
  have hk : m ^ 2 = 1 ∨ 4 ≤ m ^ 2 := by
    rcases Nat.lt_or_ge m 2 with h | h
    · left; rw [show m = 1 by omega]; rfl
    · right; nlinarith
  have hsurj : Surjective (mulA P.A m).left := (hL.mulN S P m hm).2.2.1
  have haff : IsAffine (baseOver S).left := ‹IsAffine S›
  obtain ⟨b, hb⟩ := hb₀ (baseOver S) (𝟙 _)
  refine span_eq_top_of_functionals b _ fun 𝔪 h𝔪 l hl y => ?_
  obtain ⟨K, _, _, u, hu⟩ := exists_geomPoint (baseOver S).left 𝔪 h𝔪
  let w : Spec (CommRingCat.of K) ⟶ S := u
  let h : Over.mk w ⟶ baseOver S := Over.homMk w (Category.comp_id _)
  have haffK : IsAffine (Over.mk w).left := inferInstanceAs (IsAffine (Spec _))
  have hntK : Nontrivial Γ((Over.mk w).left, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom.domain_nontrivial
  obtain ⟨b', hb'⟩ := hb₀ (Over.mk w) h
  obtain ⟨b₁', hb₁'⟩ := hth (Over.mk w) h
  refine (hu _).1 (functional_mem_of_span h.left.appTop.hom (pullM P.A P.L (m ^ 2 : ℕ) h) b b'
    (fun i => by rw [hb, hb', pullM_id P.A P.isLB]) _ ?_ l (fun c => (hu _).2 (hl c)) y)
  obtain ⟨ρ', k₁, -, k₃, k₄⟩ := thetaGrp_acts_linearly hL.globalFns S P (m ^ 2 : ℕ) (Over.mk w)
  choose U' hU' using fun c => exists_theta_pull P.A P.isLB h (U c)
  have e : ∀ c, pullM P.A P.L (m ^ 2 : ℕ) h (SecM.ofSec P.A (t c)) =
      ρ' (U' c) (SecM.ofSec P.A (pullS P.A _ h s₁)) := fun c =>
    ((k₁ _ _ _).1 ((hU' c).2 _ _ (ht c))).symm
  simp only [e]
  have hI : Nonempty I := ⟨(hU K w 1 (by have := P.isAb.comm; exact one_pow _)).choose⟩
  refine span_translates_eq_top P.A
    ((secM_invariant_eq_bot_or_univ_at_geometric_point hL.polBaseChange).2 hL.irred S P K w (m ^ 2) hk
    (by rw [Nat.cast_pow]; exact pow_ne_zero _ (natCast_ne_zero w hunit))) ρ' k₁ k₃ k₄ U'
    (fun θ => ?_) _ fun h0 => ?_
  · obtain ⟨c, hc'⟩ := hU K w θ.pt ((hL.kerPow S P (m ^ 2) (Nat.one_le_pow _ _ hm) (Over.mk w) θ.pt).1 fun _ =>
      ⟨⊤, trivial, _, LB.isGen_genPull _ θ.φ θ.isGen _⟩)
    exact ⟨c, (hU' c).1.trans hc'⟩
  · obtain ⟨α', -, k₂⟩ := exists_twist_pull P.A (ψ := mulT P.A (baseOver S) m) (hm := lift_snd _ _)
      (b := 1) P.isLB hα h (ψ' := mulT P.A (Over.mk w) m) (lift_snd _ _) (mulT_comm P.A h m)
    have hint : IsIntegral (Over.mk w ⊗ P.A).left :=
      (forall_geometricallyIntegral_of_smooth_of_geometricallyConnected _ _ P.A.hom P.isAb.smooth
        P.isAb.geomConnected).geometrically_isIntegral w _ _
        (IsPullback.of_hasPullback w P.A.hom).flip
    have hz := ofSec_eq_zero_of_twist P.A P.isLB (surjective_mulT P.A m hsurj _) (k₂ _ _ hs₁) h0
    exact b₁'.ne_zero 0 ((hb₁' 0).trans hz)
end GlobalTheory.ThetaReal
