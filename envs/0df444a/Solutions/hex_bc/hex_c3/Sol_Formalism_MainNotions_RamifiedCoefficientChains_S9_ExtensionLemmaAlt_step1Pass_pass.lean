-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt.step1Pass_pass
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:39:07.990133+00:00
-- url     : https://prove2.me/submissions/aa505e34-3bdd-4d49-96aa-c5581d4d5b7f

import Definitions.hex_fb.hex_79.Def_Formalism_SharpRestriction_LevelLetterCocycles_CocyclesToWachVectorsBoundOfExtTool
import Definitions.hex_65.hex_b2.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_MemZeroSubCoe
import Definitions.hex_4c.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkMultVNonneg
import Definitions.hex_9e.hex_b5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalizationQuotientSeparatedDvd
import Definitions.hex_ef.hex_d3.Def_Formalism_SharpRestriction_LevelLetterCocycles_MultVNonneg
import Theorems.hex_f3.hex_c6.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_ExtensionLemmaAlt_finiteDimensional_filLev
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_a1.hex_4c.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_pchain_of_gen
import Theorems.hex_c4.hex_5d.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_pstep_rank
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_a4.Thm_Formalism_MainNotions_UnusedSlot80_LevR_filLev_anti
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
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
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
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
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt
theorem _root_.solution [NeZero n] (hA : Formalism.MainNotions.LiftingTheory.CaseA W) (hT : IsCrys PD T.ρ) (ζ : LL)
    (hζ : IsPrimitiveRoot ζ PD.p) (hEx : Sh.ExpRules W) (hER : Sh.ExpRing W) (hK : Sh.LemK W)
    (hFD : Sh.FilDim W) (c : ZMod n) (τ : K →ₐ[Qp] LL) (hτ : Formalism.MainNotions.LiftingTheory.Over W τ c)
    (hfd : FiniteDimensional LL ↥(DcrisL PD T.ρ (W.emb c))) [IsDomain O] [IsPrincipalIdealRing O]
    [IsFractionRing O LL] {FF : Type} [AddCommGroup FF] [Module O FF] [Module.Finite O FF]
    (u : FF →ₗ[O] W.DD T) (a m : ℕ)
    (hu : ∀ f, Formalism.MainNotions.CrystallineLiftingInputs.DL W T c (u f) ∧ Formalism.MainNotions.LiftingTheory.qp W ^ a • u f ∈ W.N T ∧
      Formalism.MainNotions.CrystallineLiftingInputs.InPN W T 1 (W.γ T (u f) - u f))
    (hdim : ∑ k ∈ Finset.Ico (-(a : ℤ)) 0, multV PD T.ρ τ k ≤ (m : ℤ)) :
    (∀ (lenO : ℕ∞) (cc : ℝ) (A : Submodule O FF),
      ∃ B, PChain lenO m cc A B 1 0 ∧ ∀ f ∈ B, u f ∈ W.N T) ∧ (m = 0 → ∀ f, u f ∈ W.N T) := by
  have hlev : W.lev c ζ (Formalism.MainNotions.LiftingTheory.qp W ^ a) ≠ 0 := by
    obtain ⟨⟨w, hw, hq⟩, -, -⟩ := hER hA c ζ hζ
    rw [map_pow, hq, mul_pow]
    exact mul_ne_zero (pow_ne_zero _ hw.ne_zero) (pow_ne_zero _ PowerSeries.X_ne_zero)
  have R := hEx hA T hT c ζ hζ
  have hex : ∀ f, ∃! d, Sh.IsExp W T c ζ (u f) d := fun f => R.1 (u f) _ (hu f).2.1 hlev
  choose ex hexs huniq using hex
  have ex_add : ∀ f g, ex (f + g) = ex f + ex g := fun f g =>
    (huniq (f + g) _ (by rw [map_add]; exact R.2.2.1 _ _ _ _ (hexs f) (hexs g))).symm
  have ex_smul : ∀ (r : O) f, ex (r • f) = fun k => algebraMap O LL r • ex f k := fun r f =>
    (huniq (r • f) _ (by rw [map_smul]; exact R.2.2.2.1 r _ _ (hexs f))).symm
  set F0 := Formalism.MainNotions.WachCoordinates.FilLev W T c 0 0 with hF0
  set Fa := Formalism.MainNotions.WachCoordinates.FilLev W T c 0 (-(a : ℤ)) with hFa
  let φ : FF →+ (T.V ⊗[Qp] BdR) ⧸ F0 :=
    AddMonoidHom.mk' (fun f => Submodule.Quotient.mk (ex f 0)) (fun f g => by
      simp only [ex_add, Pi.add_apply, Submodule.Quotient.mk_add])
  have hφ : ∀ (r : O) f, φ (r • f) = algebraMap O LL r • φ f := by
    intro r f
    simp only [φ, AddMonoidHom.mk'_apply, ex_smul, Submodule.Quotient.mk_smul]
  have hLK : ∀ f, ex f 0 ∈ Fa ∧ (u f ∈ W.N T ↔ ex f 0 ∈ F0) := by
    intro f
    have hj : ∃ j : ℕ, ((PD.p : ℕ) : O) ^ j • (W.γ T (u f) - u f) ∈ W.N T := by
      obtain ⟨y, hy, -, he⟩ := (hu f).2.2
      exact ⟨0, by rw [pow_zero, one_smul, he]; exact (W.N T).smul_mem _ hy⟩
    exact (hK hA T hT c ζ hζ (u f) (ex f) (hu f).1 (hexs f) hj).2 a (hu f).2.1
  have hker : ∀ f, φ f = 0 ↔ u f ∈ W.N T := by
    intro f
    rw [(hLK f).2]
    exact Submodule.Quotient.mk_eq_zero _
  have := finiteDimensional_filLev W T c hfd (-(a : ℤ))
  have := finiteDimensional_filLev W T c hfd 0
  let Aq := Fa.map F0.mkQ
  have hle : F0 ≤ Fa := Formalism.MainNotions.UnusedSlot80.LevR.filLev_anti W T c 0 (by omega : -(a : ℤ) ≤ 0)
  have hAq : finrank LL ↥Aq ≤ m := by
    let g := F0.mkQ ∘ₗ Fa.subtype
    have hr : LinearMap.range g = Aq := by
      rw [LinearMap.range_comp, Submodule.range_subtype]
    have hk : LinearMap.ker g = F0.comap Fa.subtype := by
      rw [LinearMap.ker_comp, Submodule.ker_mkQ]
    have h1 := LinearMap.finrank_range_add_finrank_ker g
    rw [hr, hk, (Submodule.comapSubtypeEquivOfLe hle).finrank_eq] at h1
    have h2 := (hFD hA T hT c τ hτ).2 (-(a : ℤ)) 0 (by omega)
    rw [← hF0, ← hFa] at h2
    omega
  have hrange : ∀ f, φ f ∈ Aq := fun f => Submodule.mem_map_of_mem (hLK f).1
  refine ⟨fun lenO cc A => ?_, fun hm0 f => ?_⟩
  · let φA : ↥A →+ (T.V ⊗[Qp] BdR) ⧸ F0 := φ.comp A.subtype.toAddMonoidHom
    have hφA : ∀ (r : O) (x : ↥A), φA (r • x) = algebraMap O LL r • φA x := fun r x => hφ r x
    have hm : finrank LL ↥(Submodule.span LL (Set.range φA)) ≤ m := by
      have : FiniteDimensional LL ↥Aq := inferInstance
      refine le_trans (Submodule.finrank_mono ?_) hAq
      rw [Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      exact hrange x
    refine ⟨Formalism.MainNotions.N.Pv.LocalLengthBound.zeroSub A φA hφA,
      Formalism.MainNotions.N.Pv.LocalLengthBound.pchain_of_gen (Formalism.MainNotions.N.Pv.LocalLengthBound.pstep_rank A φA hφA hm), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (hker _).1 hy
  · subst hm0
    have h0 : Aq = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
    have := hrange f
    rw [h0, Submodule.mem_bot] at this
    exact (hker f).1 this
end Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt
