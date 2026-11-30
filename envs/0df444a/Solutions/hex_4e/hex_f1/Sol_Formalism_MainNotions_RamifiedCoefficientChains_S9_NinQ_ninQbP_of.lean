-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.S9.NinQ.ninQbP_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:51:50.19542+00:00
-- url     : https://prove2.me/submissions/a7aff358-e0c3-40bf-b630-602542f25516

import Mathlib
import Definitions.hex_25.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeBoundsOfThreeParts
import Definitions.hex_ee.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_XDvdLevCQ
import Definitions.hex_6d.hex_36.Def_Formalism_SharpRestriction_LevelLetterCocycles_ConvEqSum
import Definitions.hex_38.hex_d9.Def_Formalism_SharpRestriction_LevelLetterCocycles_EqZeroOfMemSum
import Definitions.hex_70.hex_82.Def_Formalism_SharpRestriction_LevelLetterCocycles_CardBasisEq
import Definitions.hex_10.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniformizerMemDeltaInvariants
import Definitions.hex_3a.hex_72.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmaDN0OfAdmits
import Theorems.hex_00.hex_90.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_NinQ_fd_DdRE
import Theorems.hex_19.hex_82.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_NinQ_jumps_le
import Theorems.hex_cb.hex_14.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_NinQ_phispan_le
import Theorems.hex_68.hex_36.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_NinQ_coeff_vanish
import Theorems.hex_2c.hex_26.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_NinQ_reconstruct
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_07.hex_bc.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_rk_lift
import Theorems.hex_be.hex_ee.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_LD_uniformizer_mem_delta_invariants
import Theorems.hex_77.hex_d3.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_LevW_lev_eq_levC
import Theorems.hex_9d.hex_87.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_LevW_q_pow_dvd
import Theorems.hex_d2.hex_ac.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PStep_congr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c4.hex_c4.Thm_P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_rk_jumps__f42f61c5043e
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
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.NinQ
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n]
    (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9.NinQ
theorem _root_.solution [IsLocalRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
    (hE : Formalism.MainNotions.RamifiedCoefficientChains.DcrisExactStrict PD LL) (hC : Formalism.MainNotions.RamifiedCoefficientChains.CrysSubQuot PD LL)
    (hQ : Formalism.MainNotions.RamifiedCoefficientChains.DdREqDcris PD LL) (Pt : ZMod n → LL → (K →ₐ[Qp] LL) → Prop)
    (hP4 : Formalism.MainNotions.DeltaInvariantLattices.P4W W Pt) (hP5 : Formalism.MainNotions.DeltaInvariantLattices.P5W W) (hP9 : Formalism.MainNotions.DeltaInvariantLattices.P9W W)
    (hPt : Formalism.MainNotions.LiftingTheory.CaseA W → 11 ≤ PD.p → ∀ (i : ZMod n) (ζ : LL), IsPrimitiveRoot ζ PD.p →
      ∃ τ : K →ₐ[Qp] LL, Formalism.MainNotions.LiftingTheory.Over W τ i ∧ Pt i ζ τ)
    (hpm : ((PD.p : ℕ) : O) ∈ IsLocalRing.maximalIdeal O) : Formalism.MainNotions.RamifiedCoefficientChains.S9.LD.NinQbP W := by
  intro d T₁ T₂ F b S η m hS hm i hi x hx
  classical
  have hK : Function.Bijective (algebraMap K₀ K) := hS.1.1
  have hs1 : W.s = 1 := hS.1.2.1
  have hp2' : PD.p ≠ 2 := hS.1.2.2
  obtain ⟨hdom, hdvr, hfrac⟩ := hS.2.2.2.1
  obtain ⟨ζ₀, hζ₀⟩ := hS.2.2.2.2.1
  have hT : IsCrys PD T₂.ρ := hS.2.2.2.2.2.1.2.1
  have hie : (i.val + d) % 2 = 0 := (Finset.mem_filter.mp hi).2
  have hpp := PD.hp
  have hp2 : 2 ≤ PD.p := hpp.two_le
  have hinj : Function.Injective (algebraMap O LL) := IsFractionRing.injective O LL
  have hp0 : ((PD.p : ℕ) : LL) ≠ 0 := by
    intro h0
    have h2 := W.v_l
    rw [h0, AddValuation.map_zero] at h2
    simp at h2
  have hfin1 : finrank K₀ K = 1 := by
    have := (LinearEquiv.ofBijective (Algebra.linearMap K₀ K) hK).finrank_eq
    rw [Module.finrank_self] at this
    exact this.symm
  obtain ⟨hcardΔ, -, h9⟩ := hP9 T₂ hT hs1 hp2'
  obtain ⟨hring, hmod⟩ := h9 hfin1
  obtain ⟨⟨r, bb, hbΔ, huniq, -⟩, -⟩ := hmod
  have hbN : ∀ a, bb a ∈ W.N T₂ := fun a => (hbΔ a).1
  obtain ⟨w, hw⟩ := hring.2.2.2.2.1
  have hw' : W.q = (w : LetA O n) * Formalism.MainNotions.LiftingTheory.qp W := by
    rw [hw]
    congr 1
    funext j
    simp [Formalism.MainNotions.DeltaInvariantLattices.Eat, Formalism.MainNotions.LiftingTheory.qp]
  have hcard : W.DelF.card = PD.p - 1 := by rw [hcardΔ, hfin1, Nat.div_one]
  have hunit : IsUnit ((W.DelF.card : ℕ) : O) := by
    by_contra hnu
    have h1 : ((W.DelF.card : ℕ) : O) ∈ IsLocalRing.maximalIdeal O := hnu
    have h2 : ((PD.p : ℕ) : O) - ((W.DelF.card : ℕ) : O) = 1 := by
      rw [hcard, Nat.cast_sub (by omega)]; simp
    have h3 := Submodule.sub_mem _ hpm h1
    rw [h2] at h3
    exact (IsLocalRing.maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).mpr h3)
  obtain ⟨κ, hκ⟩ := hunit.exists_left_inv
  obtain ⟨τ, hτ⟩ := Formalism.MainNotions.N.Pv.LocalLengthBound.rk_lift hK (W.emb i)
  have hfd := fd_DdRE W hQ hS i τ hτ
  have hjτ := jumps_le W hE hC hQ hS hm i hie τ hτ
  let Mf : ZMod n → ℕ := fun j => b j + S + η
  let hf : ZMod n → ℕ := fun j => if j = i then 0 else b j + S + η
  have hJL : Formalism.MainNotions.DeltaInvariantLattices.JumpsLet W T₂ Mf hf := by
    intro τ' j hτ' a ha
    have hw2 := Formalism.MainNotions.N.Pv.LocalLengthBound.rk_jumps₂ W hE hC hQ hS j τ' hτ' a ha
    have hbound : -((b j + S + η : ℕ) : ℤ) ≤ a ∧ a ≤ ((b j + S + η : ℕ) : ℤ) := by
      unfold JumpWinS at hw2
      split_ifs at hw2 <;> (simp only [Set.mem_union, Set.mem_Icc] at hw2; push_cast; omega)
    simp only [Mf, hf, Set.mem_Icc]
    split_ifs with hji
    · subst hji
      have := jumps_le W hE hC hQ hS hm j hie τ' hτ' a ha
      simp only [Set.mem_Iic] at this
      push_cast at hbound ⊢
      omega
    · push_cast at hbound ⊢
      omega
  have h5 := hP5 T₂ Mf hf hT hJL
  have hxNl : x ∈ W.Nl T₂ i := ⟨x, hx.1, by simpa using hx.2.1⟩
  have h52 := h5.2.1 i x hxNl
  simp only [hf, if_true, pow_zero, one_smul] at h52
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp (phispan_le W T₂ i bb huniq h52)
  have hpa : ∀ a, W.Q ^ (Mf i) • W.φD T₂ ((letE (i - 1) : LetA O n) • bb a) ∈ W.N T₂ :=
    fun a => h5.1 i _ ⟨bb a, hbN a, rfl⟩
  have hroot : ∀ ζ : LL, IsPrimitiveRoot ζ PD.p → ∀ a,
      (PowerSeries.X : PowerSeries LL) ^ (b i) ∣ W.lev i ζ (g a) := by
    intro ζ hζ
    obtain ⟨τζ, hτζ, hPtζ⟩ := hPt hS.1 hS.2.1 i ζ hζ
    have := fd_DdRE W hQ hS i τζ hτζ
    exact coeff_vanish W Pt hK hQ T₂ hT (hP4 T₂ hT) i ζ τζ hτζ hPtζ hζ hp2 hp0 hs1 bb hbN huniq
      (Mf i) hpa (b i) (jumps_le W hE hC hQ hS hm i hie τζ hτζ) x hx.1 hx.2.1 g hg
  have hdiv : ∀ a, ∃ h : PowerSeries O, g a i = W.q₀ ^ (b i) * h := fun a =>
    Formalism.MainNotions.RamifiedCoefficientChains.S9.LevW.q_pow_dvd W hpp hpm hinj hζ₀ i (b i) (g a i)
      (fun ζ hζ => by rw [← Formalism.MainNotions.RamifiedCoefficientChains.S9.LevW.lev_eq_levC]; exact hroot ζ hζ a)
  choose h hh using hdiv
  exact reconstruct W T₂ i (Formalism.MainNotions.RamifiedCoefficientChains.S9.LD.uniformizer_mem_delta_invariants W) w hw' κ hκ bb hbΔ x hx g hg (b i) h hh
end Formalism.MainNotions.RamifiedCoefficientChains.S9.NinQ
