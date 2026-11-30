-- Prove2me | solution 1 for GlobalTheory.TateFin.nondeg_torsion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:12:35.617768+00:00
-- url     : https://prove2.me/submissions/68a3de6a-63a6-4916-a52b-79ca589df416

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_e3.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamificationTwoAndConjugationAtQAndD
import Definitions.hex_03.hex_42.Def_ReciprocityTheory_NeutralLocalFields_LocalFieldComparison_Transport
import Definitions.hex_1e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_H2EquivOfTorsionCharacter
import Definitions.hex_f0.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoefficientRingIntegersCompactAdicProperties
import Definitions.hex_74.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TatePairingLatticeQuotientsNondegenerate
import Theorems.hex_fc.hex_86.Thm_GlobalTheory_TateFin_cob_of_cob_ambient
import Theorems.hex_f0.hex_ac.Thm_GlobalTheory_TateFin_nondeg_of_perfect
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_27.hex_b7.Thm_GlobalTheory_Cyc_IsCyc_continuous
import Theorems.hex_ca.hex_03.Thm_GlobalTheory_Cyc_TwistLift_contAction_charRep
import Theorems.hex_5c.hex_5e.Thm_GlobalTheory_Cyc_TwistLift_continuous_toZModPow
import Theorems.hex_8d.hex_b5.Thm_GlobalTheory_TateTop_exists_dual_ne_zero
import Theorems.hex_93.hex_a5.Thm_GlobalTheory_TateTop_exists_gen
import Theorems.hex_e4.hex_3a.Thm_GlobalTheory_TateTop_exists_gen_all
import Theorems.hex_a3.hex_75.Thm_GlobalTheory_TateTop_finite_span
import Theorems.hex_20.hex_0b.Thm_GlobalTheory_TateTop_smul_eq_val
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TateFin
open GlobalTheory.TateTop GlobalTheory.Cyc GlobalTheory.Cyc.TwistLift ReciprocityTheory.Gal ReciprocityTheory.Neutral.Bridge
variable {l : ℕ} [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G]
namespace GlobalTheory.TateFin
theorem _root_.solution [CompactSpace G] [ContinuousMul G] {χ : G →* ℤ_[l]ˣ}
    (hχ : Continuous fun g => (χ g : ℤ_[l]))
    (hT : ∀ (k : ℕ) (M : Type) [AddCommGroup M] [Module (ZMod (l ^ (k + 1))) M] [Finite M]
      [TopologicalSpace M] [DiscreteTopology M] (rho : Representation (ZMod (l ^ (k + 1))) G M)
      (hrho : ContAction rho), DualityFor (redChar χ (k + 1)) rho hrho)
    {X N D : Type} [AddCommGroup X] [AddCommGroup N] [AddCommGroup D] [Module ℤ_[l] D] [Finite X]
    [Finite N] (htor : ∀ a : D, ∃ r : ℕ, (l : ℤ_[l]) ^ r • a = 0) {n : ℕ}
    (hX : ∀ x : X, l ^ n • x = 0) (hN : ∀ y : N, l ^ n • y = 0) (a : G → X → X) (a' : G → N →+ N)
    (h1 : ∀ y, a' 1 y = y) (hm : ∀ g h y, a' (g * h) y = a' g (a' h y))
    (hlc : ∀ y, IsLocallyConstant fun g => a' g y) (β : X →+ N →+ D)
    (he : ∀ g x y, β (a g x) (a' g y) = (χ g : ℤ_[l]) • β x y) {s : D} (hs : s ≠ 0)
    (hβ1 : ∀ x, x ≠ 0 → ∃ y, β x y = s) (hβ2 : ∀ y, y ≠ 0 → ∃ x, β x y = s) :
    (∀ c : G → X, IsLocallyConstant c → (∀ g h, c (g * h) = c g + a g (c h)) →
      (∀ c' : G → N, IsLocallyConstant c' → (∀ g h, c' (g * h) = c' g + a' g (c' h)) →
        ∃ b : G → D, IsLocallyConstant b ∧ ∀ p : G × G, β (c p.1) (a' p.1 (c' p.2)) = cob χ b p) →
      ∃ x, ∀ g, c g = a g x - x) ∧
    (∀ c' : G → N, IsLocallyConstant c' → (∀ g h, c' (g * h) = c' g + a' g (c' h)) →
      (∀ c : G → X, IsLocallyConstant c → (∀ g h, c (g * h) = c g + a g (c h)) →
        ∃ b : G → D, IsLocallyConstant b ∧ ∀ p : G × G, β (c p.1) (a' p.1 (c' p.2)) = cob χ b p) →
      ∃ y, ∀ g, c' g = a' g y - y) := by
  obtain ⟨c₀, hc₀⟩ := exists_gen_all hχ fun r => by
    have : NeZero (l ^ (r + 1)) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
    exact exists_gen hχ
      (hT r (ZMod (l ^ (r + 1))) (ReciprocityTheory.Gal.charRep (redChar χ (r + 1)))
        (contAction_charRep _ ((continuous_toZModPow _).comp hχ))).1
      fun M _ _ _ _ _ rho hrho => (hT r M rho hrho).2.2.2.2
  obtain ⟨m, hWf, hWm⟩ := finite_span htor
    ((Set.finite_range fun p : X × N => β p.1 p.2).insert s)
  set W := Submodule.span ℤ_[l] (insert s (Set.range fun p : X × N => β p.1 p.2)) with hWdef
  have hsW : s ∈ W := Submodule.subset_span (Set.mem_insert _ _)
  have hβW : ∀ x y, β x y ∈ W := fun x y =>
    Submodule.subset_span (Set.mem_insert_of_mem _ ⟨(x, y), rfl⟩)
  have hW : ∀ w : W, (l : ℤ_[l]) ^ (n + m + 1) • w = 0 := fun w => by
    rw [show n + m + 1 = (n + 1) + m by ring, pow_add, mul_smul, hWm, smul_zero]
  have : NeZero (l ^ (n + m + 1)) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  obtain ⟨_⟩ : Nonempty (Module (ZMod (l ^ (n + m + 1))) X) := ⟨AddCommGroup.zmodModule fun x => by
    rw [show n + m + 1 = (m + 1) + n by ring, pow_add, mul_smul, hX, smul_zero]⟩
  obtain ⟨_⟩ : Nonempty (Module (ZMod (l ^ (n + m + 1))) N) := ⟨AddCommGroup.zmodModule fun x => by
    rw [show n + m + 1 = (m + 1) + n by ring, pow_add, mul_smul, hN, smul_zero]⟩
  obtain ⟨_⟩ : Nonempty (Module (ZMod (l ^ (n + m + 1))) W) := ⟨AddCommGroup.zmodModule fun x => by
    rw [← Nat.cast_smul_eq_nsmul ℤ_[l], Nat.cast_pow, hW]⟩
  obtain ⟨ψ, hψ⟩ := exists_dual_ne_zero (n := l ^ (n + m + 1)) (x := (⟨s, hsW⟩ : W))
    fun h => hs (congrArg Subtype.val h)
  have hψs : ∀ (u : ℤ_[l]) (w : W), ψ (u • w) = PadicInt.toZModPow (n + m + 1) u * ψ w := fun u w => by
    rw [smul_eq_val hW, map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val]
  let : TopologicalSpace N := ⊥
  have : DiscreteTopology N := ⟨rfl⟩
  let rho : Representation (ZMod (l ^ (n + m + 1))) G N :=
    { toFun := fun g => (a' g).toZModLinearMap _
      map_one' := LinearMap.ext h1
      map_mul' := fun g h => LinearMap.ext (hm g h) }
  have hcont : Continuous fun p : G × N => a' p.1 p.2 :=
    continuous_prod_of_discrete_right.2 fun y => (hlc y).continuous
  let β' : X →ₗ[ZMod (l ^ (n + m + 1))] N →ₗ[ZMod (l ^ (n + m + 1))] ZMod (l ^ (n + m + 1)) :=
    (AddMonoidHom.mk' (fun x => (AddMonoidHom.mk' (fun y => ψ ⟨β x y, hβW x y⟩) fun y y' => by
      rw [← map_add]; exact congrArg ψ (Subtype.ext (map_add _ _ _))).toZModLinearMap _)
      fun x x' => LinearMap.ext fun y => by
        change ψ ⟨β (x + x') y, _⟩ = ψ ⟨β x y, _⟩ + ψ ⟨β x' y, _⟩
        rw [← map_add]
        exact congrArg ψ (Subtype.ext (by simp))).toZModLinearMap _
  have hβ' : ∀ x y, β' x y = ψ ⟨β x y, hβW x y⟩ := fun _ _ => rfl
  have key : ∀ (c : G → X) (c' : G → N), IsLocallyConstant c → (∀ g h, c (g * h) = c g + a g (c h)) →
      IsLocallyConstant c' → (∀ g h, c' (g * h) = c' g + a' g (c' h)) →
      (∃ b : G → D, IsLocallyConstant b ∧ ∀ p : G × G, β (c p.1) (a' p.1 (c' p.2)) = cob χ b p) →
      ∃ b : G → ZMod (l ^ (n + m + 1)), IsLocallyConstant b ∧ ∀ g h, β' (c g) (rho g (c' h)) =
        (redChar χ (n + m + 1) g : ZMod (l ^ (n + m + 1))) * b h - b (g * h) + b g := by
    rintro c c' hc hcc hc' hcc' ⟨b, hb, hbe⟩
    have hl : IsLocallyConstant fun p : G × G => a' p.1 (c' p.2) :=
      (IsLocallyConstant.iff_continuous _).2
        (hcont.comp (continuous_fst.prodMk (hc'.continuous.comp continuous_snd)))
    obtain ⟨b', hb', hbe'⟩ := cob_of_cob_ambient hc₀ htor W hW
      (z := fun p => ⟨β (c p.1) (a' p.1 (c' p.2)), hβW _ _⟩)
      ⟨(hc.comp_continuous continuous_fst).comp₂ hl fun x y => (⟨β x y, hβW x y⟩ : W),
        fun g h k => Subtype.ext (by
          change (χ g : ℤ_[l]) • β (c h) (a' h (c' k)) - β (c (g * h)) (a' (g * h) (c' k)) +
            β (c g) (a' g (c' (h * k))) - β (c g) (a' g (c' h)) = 0
          rw [← he, hcc, hcc', hm]
          simp only [map_add, AddMonoidHom.add_apply]
          abel)⟩ hb hbe
    refine ⟨fun g => ψ (b' g), hb'.comp ψ, fun g h => ?_⟩
    have e := congrArg ψ (hbe' (g, h))
    rw [cob, map_add, map_sub, hψs] at e
    exact e
  obtain ⟨H1, H2⟩ := nondeg_of_perfect (redChar χ (n + m + 1)) a rho hcont (hT (n + m) N rho hcont) β'
    (fun g x y => by
      rw [hβ', hβ']
      exact (congrArg ψ (Subtype.ext (he g x y))).trans (hψs _ ⟨_, hβW x y⟩))
    ((injective_iff_map_eq_zero _).2 fun x hx => by
      by_contra h0
      obtain ⟨y, hy⟩ := hβ1 x h0
      have e := LinearMap.congr_fun hx y
      rw [hβ'] at e
      simp only [hy] at e
      exact hψ e)
    ((injective_iff_map_eq_zero _).2 fun y hy => by
      by_contra h0
      obtain ⟨x, hx⟩ := hβ2 y h0
      have e := LinearMap.congr_fun hy x
      rw [LinearMap.flip_apply, hβ'] at e
      simp only [hx] at e
      exact hψ e)
  exact ⟨fun c hc hcc H => H1 c hc hcc fun c' hc' hcc' => key c c' hc hcc hc' hcc' (H c' hc' hcc'),
    fun c' hc' hcc' H => H2 c' hc' hcc' fun c hc hcc => key c c' hc hcc hc' hcc' (H c hc hcc)⟩
end GlobalTheory.TateFin
