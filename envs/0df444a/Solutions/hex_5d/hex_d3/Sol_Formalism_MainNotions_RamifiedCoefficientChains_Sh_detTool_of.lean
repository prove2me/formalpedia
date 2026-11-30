-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.Sh.detTool_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:40:49.535231+00:00
-- url     : https://prove2.me/submissions/f3faec33-737d-41bd-ac0d-f1d91432d7a2

import Mathlib
import Definitions.hex_e5.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExpRules
import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_7c.hex_54.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillerLevCoreOf
import Definitions.hex_ea.hex_90.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ExistsXPowMul
import Definitions.hex_4c.hex_97.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_QpEqUnit
import Definitions.hex_a4.hex_21.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_JumpsLetExists
import Definitions.hex_70.hex_82.Def_Formalism_SharpRestriction_LevelLetterCocycles_CardBasisEq
import Definitions.hex_10.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniformizerMemDeltaInvariants
import Definitions.hex_51.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_EqZeroOfPowDvd
import Definitions.hex_3a.hex_72.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmaDN0OfAdmits
import Definitions.hex_66.hex_4c.Def_Formalism_SharpRestriction_LevelLetterCocycles_EvaluationAtUniformizerPower
import Theorems.hex_c6.hex_1b.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_DT_flag_basis
import Theorems.hex_fa.hex_88.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_DT_det_unit_pow
import Theorems.hex_33.hex_96.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_DT_isBas_card
import Theorems.hex_36.hex_21.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_DT_exists_Pinv
import Theorems.hex_d9.hex_b8.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_DT_exponent
import Theorems.hex_bd.hex_d2.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_DT_sum_alpha
import Theorems.hex_48.hex_f2.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_e2
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_72.hex_8a.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_rk_fildR_anti
import Theorems.hex_73.hex_5b.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_rk_fildR_hi
import Theorems.hex_55.hex_94.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_rk_fildR_lo
import Theorems.hex_35.hex_ba.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_rk_multV_of_not_jump
import Theorems.hex_c2.hex_09.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_tauOf_unique
import Theorems.hex_a0.hex_a9.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PChain_trans
import Theorems.hex_d2.hex_ac.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PStep_congr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_dd.hex_0a.Thm_P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_NinQ__Di_eq_344543b22721
import Theorems.hex_be.hex_bb.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SatW_finrank_one_of_bij__a57de72e7ded
import Theorems.hex_23.hex_98.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
import Theorems.hex_5f.hex_a6.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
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
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_sub
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_toDV
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_cuts
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_ell
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
attribute [local simp] P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
attribute [local simp] P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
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
open Classical PowerSeries
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.Sh
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
namespace Formalism.MainNotions.RamifiedCoefficientChains.Sh
theorem _root_.solution [NeZero n] [IsDomain O] [IsFractionRing O LL] [IsLocalRing O]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O] (W : LocWach PD LL O v n)
    (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9W W) (Pt : ZMod n → LL → (K →ₐ[Qp] LL) → Prop) (h4 : Formalism.MainNotions.DeltaInvariantLattices.P4W W Pt)
    (hPt : Formalism.MainNotions.LiftingTheory.CaseA W → ∀ (i : ZMod n) (ζ : LL), IsPrimitiveRoot ζ PD.p →
      ∃ τ : K →ₐ[Qp] LL, Formalism.MainNotions.LiftingTheory.Over W τ i ∧ Pt i ζ τ)
    (hQ : Formalism.MainNotions.RamifiedCoefficientChains.DdREqDcris PD LL) (hpm : ((PD.p : ℕ) : O) ∈ IsLocalRing.maximalIdeal O)
    (hζ₀ : ∃ ζ : LL, IsPrimitiveRoot ζ PD.p) : DetTool W := by
  classical
  have hinj : Function.Injective (algebraMap O LL) := IsFractionRing.injective O LL
  intro hA T Mi hi hT hJ i τ hτ r e e' he he' M P hP
  have hs : W.s = 1 := hA.2.1
  obtain ⟨-, -, hA9⟩ := h9 T hT hs hA.2.2
  obtain ⟨hR, ⟨R, b, hb, huniq, hΔ⟩, -⟩ := hA9 (Formalism.MainNotions.UnusedSlot80.SatW.finrank_one_of_bij' hA.1)
  have hr : r = Module.finrank LL T.V := DT.isBas_card W hR T hT b hb huniq hΔ i e he
  obtain ⟨ζ, hζ⟩ := hζ₀
  obtain ⟨τ', hτ', hPt'⟩ := hPt hA i ζ hζ
  have hττ : τ' = τ := (Formalism.MainNotions.N.Pv.LocalLengthBound.tauOf_unique W hA.1 i τ' hτ').trans
    (Formalism.MainNotions.N.Pv.LocalLengthBound.tauOf_unique W hA.1 i τ hτ).symm
  have hPtτ : Pt i ζ τ := hττ ▸ hPt'
  obtain ⟨⟨hA1, hA2⟩, h3, h4'⟩ := (h4 T hT).2 i ζ τ hPtτ
  obtain ⟨-, hτQ⟩ := hQ hA.1 T.V T.ρ hT
  obtain ⟨hfd, hdim, -⟩ := hτQ τ
  haveI := hfd
  have hιD := Formalism.MainNotions.RamifiedCoefficientChains.S9.NinQ.ιDi_eq W hA.1 hQ T hT i τ hτ
  obtain ⟨lo, hlo⟩ := Formalism.MainNotions.N.Pv.LocalLengthBound.rk_fildR_lo PD T.ρ τ
  obtain ⟨Ht, hHt⟩ := Formalism.MainNotions.N.Pv.LocalLengthBound.rk_fildR_hi PD T.ρ τ
  set lo' := min lo Ht with hlo'
  set Nf : ℕ := (Ht - lo').toNat with hNf
  have hlN : lo' + (Nf : ℤ) = Ht := by omega
  let F : ℤ → Submodule LL ↥(DdRE PD T.ρ τ) := fun a =>
    (FildR PD T.ρ τ a).comap (DdRE PD T.ρ τ).subtype
  have hFa : Antitone F := fun a c hac =>
    Submodule.comap_mono (Formalism.MainNotions.N.Pv.LocalLengthBound.rk_fildR_anti PD T.ρ τ hac)
  have hFlo : F lo' = ⊤ := by
    simp only [F]
    rw [hlo lo' (min_le_left _ _), Submodule.comap_subtype_self]
  have hFhi : F (lo' + Nf) = ⊥ := by
    simp only [F]
    rw [hlN, hHt Ht le_rfl, Submodule.comap_bot, Submodule.ker_subtype]
  obtain ⟨bF0, α0, hrange, hmemα, hcoord0, hcount⟩ := DT.flag_basis F hFa lo' Nf hFlo hFhi
  have hd : Module.finrank LL ↥(DdRE PD T.ρ τ) = r := by rw [hdim, hr]
  let eqv := finCongr hd
  let bF := bF0.reindex eqv
  let α : Fin r → ℤ := fun ℓ => α0 (eqv.symm ℓ)
  have hbF : ∀ ℓ, ((bF ℓ : ↥(DdRE PD T.ρ τ)) : T.V ⊗[Qp] BdR) ∈ FildR PD T.ρ τ (α ℓ) := by
    intro ℓ
    simp only [bF, Module.Basis.reindex_apply]
    exact hmemα (eqv.symm ℓ)
  have hcoord : ∀ a (y : ↥(DdRE PD T.ρ τ)), (y : T.V ⊗[Qp] BdR) ∈ FildR PD T.ρ τ a → ∀ ℓ, α ℓ < a →
      bF.coord ℓ y = 0 := by
    intro a y hy ℓ hlt
    simp only [bF, Module.Basis.coord_apply, Module.Basis.repr_reindex_apply]
    rw [← Module.Basis.coord_apply]
    exact hcoord0 a y hy (eqv.symm ℓ) hlt
  have hαH : ∀ ℓ, α ℓ < Ht := fun ℓ => by
    have := (hrange (eqv.symm ℓ)).2
    simp only [α]
    omega
  obtain ⟨w₀, hw₀, hw₀e⟩ := DT.exponent W hR hA T i ζ hζ τ hιD hA1 hA2 h3 h4' b hb huniq hΔ e e' he he'
    M P hP bF α Ht hαH (fun a ha => hHt a ha) hbF hcoord
  obtain ⟨P', Kx, hPP'⟩ := DT.exists_Pinv W hR T hT hs b hb huniq hΔ i e e' he he' M P hP
  have hdd : P.det * P'.det = DT.Yp PD O ^ (Kx * r) := by
    rw [← Matrix.det_mul, hPP', Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, ← pow_mul]
  obtain ⟨u, w, hu, hdet, hord⟩ := DT.det_unit_pow W hinj hpm hR hA i ζ hζ P.det P'.det (Kx * r) hdd
  have hww : w = w₀ := by
    have := hord.symm.trans hw₀
    exact_mod_cast this
  refine ⟨u, w, hu, hdet, ?_⟩
  rw [hww, hw₀e]
  congr 1
  have hsumα : ∑ ℓ, α ℓ = ∑ k, α0 k := by
    simp only [α]
    exact Equiv.sum_comp eqv.symm α0
  have hfin : ∀ a, (Module.finrank LL ↥(F a) : ℤ) = Module.finrank LL ↥(FildR PD T.ρ τ a) := by
    intro a
    exact_mod_cast (Submodule.comapSubtypeEquivOfLe
      (inf_le_left : FildR PD T.ρ τ a ≤ DdRE PD T.ρ τ)).finrank_eq
  have hcnt := DT.sum_alpha α0 lo' Ht (fun k => ⟨(hrange k).1, by have := (hrange k).2; omega⟩)
    (fun a => Module.finrank LL ↥(F a)) hcount
  rw [hsumα, hcnt]
  have hmult : ∀ a, ((Module.finrank LL ↥(F a) : ℤ) - Module.finrank LL ↥(F (a + 1))) =
      multV PD T.ρ τ a := by
    intro a; rw [hfin, hfin]; rfl
  simp_rw [hmult]
  have hz1 : ∀ a, a ∉ Finset.Ico lo' Ht → multV PD T.ρ τ a = 0 := by
    intro a ha
    rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at ha
    unfold multV
    rcases ha with ha | ha
    · rw [hlo a (by omega), hlo (a + 1) (by omega), sub_self]
    · rw [hHt a ha, hHt (a + 1) (by omega), sub_self]
  have hz2 : ∀ a, a ∉ Finset.Icc (-(Mi i : ℤ)) (hi i : ℤ) → multV PD T.ρ τ a = 0 := by
    intro a ha
    apply Formalism.MainNotions.N.Pv.LocalLengthBound.rk_multV_of_not_jump
    intro hj
    exact ha (Finset.mem_Icc.2 (Set.mem_Icc.1 (hJ i τ hτ a hj)))
  have e1 : ∑ a ∈ Finset.Ico lo' Ht, a * multV PD T.ρ τ a =
      ∑ a ∈ Finset.Ico lo' Ht ∪ Finset.Icc (-(Mi i : ℤ)) (hi i : ℤ), a * multV PD T.ρ τ a :=
    Finset.sum_subset Finset.subset_union_left (fun a _ ha => by rw [hz1 a ha, mul_zero])
  have e2 : ∑ a ∈ Finset.Icc (-(Mi i : ℤ)) (hi i : ℤ), a * multV PD T.ρ τ a =
      ∑ a ∈ Finset.Ico lo' Ht ∪ Finset.Icc (-(Mi i : ℤ)) (hi i : ℤ), a * multV PD T.ρ τ a :=
    Finset.sum_subset Finset.subset_union_right (fun a _ ha => by rw [hz2 a ha, mul_zero])
  rw [e1, e2]
end Formalism.MainNotions.RamifiedCoefficientChains.Sh
