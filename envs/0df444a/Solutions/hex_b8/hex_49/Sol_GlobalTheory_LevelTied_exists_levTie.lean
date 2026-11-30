-- Prove2me | solution 1 for GlobalTheory.LevelTied.exists_levTie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:54:33.978262+00:00
-- url     : https://prove2.me/submissions/9003c314-06ac-43df-aeac-910cbcebe779

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_7e.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_CmHostUnitAddConjEqOne
import Definitions.hex_59.hex_50.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HalvesFreeAndAdjoint
import Definitions.hex_78.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeneralLinearGroupCharEqOneOfDetEqOne
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_79.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsClassicalLevelDataCoverSelfDual
import Theorems.hex_fa.hex_20.Thm_GlobalTheory_LevelTied_rho_apply
import Theorems.hex_2c.hex_5c.Thm_GlobalTheory_LevelTied_four_le_card
import Theorems.hex_3e.hex_bc.Thm_GlobalTheory_LevelTied_exists_frame
import Theorems.hex_7c.hex_af.Thm_GlobalTheory_LevelTied_tie_core
import Theorems.hex_77.hex_ab.Thm_GlobalTheory_LevelTied_image_lt_eq_range
import Theorems.hex_7c.hex_5a.Thm_GlobalTheory_LevelTied_conjI_Mfr
import Theorems.hex_d6.hex_2d.Thm_GlobalTheory_LevelTied_natCast_mem_Mfr
import Theorems.hex_21.hex_b5.Thm_GlobalTheory_LevelTied_Mfr_ne_top
import Theorems.hex_c8.hex_43.Thm_GlobalTheory_LevelTied_cop_of_nat
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_83.hex_3e.Thm_Formalism_MainNotions_G_IsCs_three_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_1c.hex_5e.Thm_GlobalTheory_HalfPairing_exists_equiv_of_span
import Theorems.hex_43.hex_4d.Thm_GlobalTheory_HalfPairing_halves_free_and_adjoint
import Theorems.hex_05.hex_0a.Thm_GlobalTheory_HalfPairing_nonempty_equiv_quot
import Theorems.hex_33.hex_fb.Thm_GlobalTheory_LevelPairing_Mfr_ne_top
import Theorems.hex_68.hex_72.Thm_GlobalTheory_generalLinearGroup_char_eq_one_of_det_eq_one
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_04.hex_b3.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_CVA_cmHostUnit_add_conj_eq_one
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.LevelTied
open GlobalTheory.SW.Lev GlobalTheory.HalfPairing
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r}
variable {La : Type} [AddCommGroup La] [Module (𝓞 E) La]
namespace GlobalTheory.LevelTied
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Geo.Tor.Level H) (Xo : Moduli Dw l) (c : Coeff l) (n : ℕ) (d : DeltaDat Xo c n) (σ : c.F →+* ℂ) (r : ℕ) (X : Data E r) (hn : r ≤ n), r = Dw.p + Dw.q → SelfD X X.Λ → d.IsLev → ¬ 3 ∣ d.pd → ∀ (ph : (Fin n → LaJ Xo c d) → c.F) (ψ : (LaI Xo c d ≃ₗ[𝓞 E] LaI Xo c d) →* c.Fˣ) (x₀ : Fin n → LaJ Xo c d), d.PhiPin ph ψ x₀ → ∃ D : SW.Level X, LevTie d σ ph D hn := by
  intro E _ _ _ H Dw l Xo c n d σ r X hn hr _ hd h3 ph ψ x₀ hph
  subst hr
  obtain ⟨-, huniq, adj, hadj, hadj'⟩ := halves_free_and_adjoint E H Dw l Xo c n d hd
  obtain ⟨-, hM, hcM, hMb, hI, -⟩ := hd
  obtain ⟨pa, pb, pc, pd, px, -⟩ := hph
  have hM0 : l.M ≠ 0 := by have := l.three_le; omega
  have hM2 : d.l₂.M ≠ 0 := by have := d.l₂.three_le; omega
  have hp : d.I * Jd d = Ideal.span {(d.pd : 𝓞 E)} := by
    have h2 := d.l₂.prod
    rw [hMb, hM, Ideal.map_mul, _root_.mul_mul_mul_comm, l.prod, Nat.cast_mul, ← Ideal.span_singleton_mul_span_singleton] at h2
    refine mul_left_cancel₀ ?_ h2
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast hM0
  have hpJ : (d.pd : 𝓞 E) ∈ Jd d :=
    (hp ▸ Ideal.mul_le_right : Ideal.span {(d.pd : 𝓞 E)} ≤ Jd d) (Ideal.mem_span_singleton_self _)
  have hprod : Mfr d.l₂ = Mfr l * Jd d := by
    rw [Mfr, hMb, Ideal.map_mul]; rfl
  have hcop : IsCoprime (Mfr l) (Jd d) := cop_of_nat hcM.symm (natCast_mem_Mfr l) hpJ
  have hbot : Mfr d.l₂ ≠ ⊥ := fun h => by
    have := natCast_mem_Mfr d.l₂
    rw [h, Ideal.mem_bot] at this
    exact hM2 (by exact_mod_cast this)
  have hle : Mfr d.l₂ ≤ Jd d := hprod ▸ Ideal.mul_le_right
  have hle' : Mfr d.l₂ ≤ Mfr l := hprod ▸ Ideal.mul_le_left
  have hJ : Jd d ≠ ⊥ := fun h => hbot (le_bot_iff.1 (h ▸ hle))
  haveI : Finite (𝓞 E ⧸ Jd d) := Ideal.finiteQuotientOfFreeOfNeBot _ hJ
  haveI := Dw.fin
  haveI := Dw.proj
  obtain ⟨e⟩ : Nonempty (LaJ Xo c d ≃ₗ[𝓞 E] (Fin (Dw.p + Dw.q) → 𝓞 E ⧸ Jd d)) :=
    nonempty_equiv_quot (N := Dw.La) (Jd d) _ Dw.rank
  rw [image_lt_eq_range hn] at px
  obtain ⟨e₀, he₀⟩ := exists_equiv_of_span _ _ e _ px
  let χ : (LaJ Xo c d ≃ₗ[𝓞 E] LaJ Xo c d) →* ℂˣ := (Units.map (σ : c.F →* ℂ)).comp
    (MonoidHom.mk' (fun g => (ψ (adj g))⁻¹) fun g g' => by rw [hadj, map_mul, mul_inv, mul_comm])
  let ext : (Fin (Dw.p + Dw.q) → LaJ Xo c d) → Fin n → LaJ Xo c d := fun x b =>
    if h : b.val < Dw.p + Dw.q then x ⟨b, h⟩ else 0
  have hext : ∀ x i, ext x (Fin.castLE hn i) = x i := fun x i => dif_pos i.2
  let f : (Fin (Dw.p + Dw.q) → LaJ Xo c d) → ℂ := fun x => σ (ph (ext x))
  have hf : ∀ x, σ (ph x) = f fun i => x (Fin.castLE hn i) := fun x =>
    congrArg σ (pa _ _ fun b hb => (hext (fun i => x (Fin.castLE hn i)) ⟨b, hb⟩).symm)
  have hfg : ∀ g : LaJ Xo c d ≃ₗ[𝓞 E] LaJ Xo c d,
      f (fun i => g (x₀ (Fin.castLE hn i))) = (χ g : ℂˣ) := fun g => by
    rw [← hf fun b => g (x₀ b), pc (adj g) g ((hadj' _ _).2 rfl), pd, _root_.mul_one]
    rfl
  have hchar : ∀ g : GL (Fin (Dw.p + Dw.q)) (𝓞 E ⧸ Jd d),
      (g : Matrix (Fin (Dw.p + Dw.q)) (Fin (Dw.p + Dw.q)) (𝓞 E ⧸ Jd d)).det = 1 → χ (rho e₀ g) = 1 :=
    generalLinearGroup_char_eq_one_of_det_eq_one _ _ _ (χ.comp (rho e₀)) (four_le_card d.pd
      (Nat.odd_mul.1 (hM ▸ d.l₂.odd)).2 h3
      (by rw [← map_natCast (Ideal.Quotient.mk (Jd d)), Ideal.Quotient.eq_zero_iff_mem]; exact hpJ))
  obtain ⟨β, hβ, hβ'⟩ := exists_frame X (Mfr d.l₂) hbot
  let G := (Matrix.GeneralLinearGroup.map (n := Fin (Dw.p + Dw.q)) (Ideal.Quotient.factor hle')).ker
  let D : SW.Level X :=
    { 𝔪 := Mfr d.l₂
      proper := Mfr_ne_top _
      ne_bot := hbot
      cop := by
        rw [conjI_Mfr, Ideal.isCoprime_iff_sup_eq, sup_comm]; exact d.l₂.coprime
      odd := cop_of_nat (Nat.coprime_two_right.2 d.l₂.odd) (natCast_mem_Mfr _) (Ideal.mem_span_singleton_self _)
      β := β
      β_mem := hβ
      β_span := hβ'
      J := G
      lam := (χ.comp ((rho e₀).comp (Matrix.GeneralLinearGroup.map (Ideal.Quotient.factor hle)))).comp G.subtype
      w := H.w0
      w_int := H.w0.2
      w_tr := by
        have := congrArg (fun a : 𝓞 E => (a : E)) (PullbackSections.CVA.cmHostUnit_add_conj_eq_one H)
        simpa [H.bar_eq, cc] using this }
  have hG : ∀ k : GL (Fin (Dw.p + Dw.q)) (𝓞 E ⧸ Mfr d.l₂), k ∈ G ↔ ∀ i j, ∃ a ∈ Mfr l,
      (k : Matrix (Fin (Dw.p + Dw.q)) (Fin (Dw.p + Dw.q)) (𝓞 E ⧸ Mfr d.l₂)) i j - (1 : Matrix (Fin (Dw.p + Dw.q)) (Fin (Dw.p + Dw.q)) (𝓞 E ⧸ Mfr d.l₂)) i j =
        Ideal.Quotient.mk (Mfr d.l₂) a := fun k => by
    rw [MonoidHom.mem_ker, Matrix.GeneralLinearGroup.ext_iff]
    refine forall₂_congr fun i j => ?_
    have key : ∀ u : 𝓞 E ⧸ Mfr d.l₂, Ideal.Quotient.factor hle' u = 0 ↔
        ∃ a ∈ Mfr l, u = Ideal.Quotient.mk (Mfr d.l₂) a := fun u => by
      constructor
      · intro h
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
        exact ⟨a, Ideal.Quotient.eq_zero_iff_mem.1 h, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact Ideal.Quotient.eq_zero_iff_mem.2 ha
    rw [← key, map_sub, sub_eq_zero]
    have h1 : Ideal.Quotient.factor hle'
        ((1 : Matrix (Fin (Dw.p + Dw.q)) (Fin (Dw.p + Dw.q)) (𝓞 E ⧸ Mfr d.l₂)) i j) =
        (1 : Matrix (Fin (Dw.p + Dw.q)) (Fin (Dw.p + Dw.q)) (𝓞 E ⧸ Mfr l)) i j := by
      simp only [Matrix.one_apply]
      split_ifs <;> simp
    rw [h1]
    rfl
  refine ⟨D, rfl, hprod, hcop, rfl, hG, fun k hk => hchar _ ?_, fun L hL δ hδ hLδ => ?_⟩
  · change ((Ideal.Quotient.factor hle).mapMatrix _).det = 1
    rw [← RingHom.map_det]
    exact (congrArg _ hk).trans (map_one _)
  · haveI : Finite (LaJ Xo c d) := Finite.of_equiv _ e.symm.toEquiv
    haveI : Finite (LaJ Xo c d ≃ₗ[𝓞 E] LaJ Xo c d) :=
      Finite.of_injective (fun g => (g : LaJ Xo c d → LaJ Xo c d)) DFunLike.coe_injective
    obtain ⟨t, ht, H⟩ := tie_core D hprod hcop (fun k => (hG k).2) e f
      (fun x hx => by
        have := pb (ext x) fun h => hx (by simp only [f, h, map_zero])
        rwa [image_lt_eq_range hn, funext (hext x)] at this)
      (fun z hz => by
        obtain ⟨g, hg, -⟩ := huniq _ z px hz
        rw [← funext hg, hfg]
        refine Complex.norm_eq_one_of_pow_eq_one (n := Nat.card (LaJ Xo c d ≃ₗ[𝓞 E] LaJ Xo c d)) ?_ Nat.card_pos.ne'
        rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one, Units.val_one])
      (fun z hz k a ha => by
        obtain ⟨g, hg, -⟩ := huniq _ z px hz
        have h1 := rho_apply e₀ (Matrix.GeneralLinearGroup.map (Ideal.Quotient.factor hle) k.1) a (by
          change _ = (k.1.1).map _
          rw [← ha, Matrix.map_map]; rfl)
        simp only [he₀] at h1
        have h2 := hfg (g * rho e₀ (Matrix.GeneralLinearGroup.map (Ideal.Quotient.factor hle) k.1))
        simp only [LinearEquiv.mul_apply, h1, map_sum, map_smul] at h2
        rw [← funext hg, hfg]
        exact h2.trans (by rw [map_mul, Units.val_mul]; rfl)) hL δ hδ hLδ hn
    exact ⟨t, ht, fun xs y h1 h2 => (hf _).trans (H _ y h1 h2)⟩
end GlobalTheory.LevelTied
