-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.final_HCMultDSG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:50:21.461759+00:00
-- url     : https://prove2.me/submissions/5dfb9ef5-2689-4322-aa6c-c84f31ae494a

import Definitions.hex_64.hex_7b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_EquivSigLamOfIsDS
import Definitions.hex_4b.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_AllSmoothOfKType
import Definitions.hex_2e.hex_bf.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_FinalA
import Definitions.hex_ed.hex_05.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_FinalExists
import Definitions.hex_a4.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DiscreteSeriesUniqueLargeGap
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d3.hex_db.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_kStable
import Theorems.hex_98.hex_1f.Thm_ReciprocityTheory_ChartRestriction_DS_admissible
import Theorems.hex_ed.hex_8b.Thm_ReciprocityTheory_ChartRestriction_DS_casOnDatum_of_isDS
import Theorems.hex_42.hex_33.Thm_ReciprocityTheory_ChartRestriction_DS_data_closGen_eq_top
import Theorems.hex_34.hex_33.Thm_ReciprocityTheory_ChartRestriction_DS_data_kfin_le
import Theorems.hex_9d.hex_0b.Thm_ReciprocityTheory_ChartRestriction_DS_exists_datum_of_isKTypeOf
import Theorems.hex_cd.hex_02.Thm_ReciprocityTheory_ChartRestriction_DS_finalA_le_sup
import Theorems.hex_f6.hex_21.Thm_ReciprocityTheory_ChartRestriction_DS_finalA_wt_mem
import Theorems.hex_1d.hex_d7.Thm_ReciprocityTheory_ChartRestriction_DS_isDerivedOn_smE
import Theorems.hex_2b.hex_6a.Thm_ReciprocityTheory_ChartRestriction_DS_isInfUnitary_of_isDerivedOn
import Theorems.hex_78.hex_d8.Thm_ReciprocityTheory_ChartRestriction_DS_isKStableSub_of_kStable
import Theorems.hex_1d.hex_c1.Thm_ReciprocityTheory_ChartRestriction_DS_isKUnitary_of_isInfUnitary
import Theorems.hex_c9.hex_05.Thm_ReciprocityTheory_ChartRestriction_DS_isWtOn_iff
import Theorems.hex_b8.hex_f6.Thm_ReciprocityTheory_ChartRestriction_DS_prFst_apply
import Theorems.hex_93.hex_2f.Thm_ReciprocityTheory_ChartRestriction_DS_prSnd_apply
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.prFst_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.prSnd_apply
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
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution :
    ∀ (n : ℕ) (ε : Fin n → Bool) (lam : Fin n → ℝ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), Formalism.QuantumDeterminants.IsHCParam lam →
      Formalism.MainNotions.S.IsDS ε lam σ → ∀ h : ℝ, Formalism.QuantumDeterminants.GapAtLeast ε lam h →
      (n : ℝ) * (pOf ε : ℝ) * (qOf ε : ℝ) + 1 < h →
      ∀ S : Submodule ℂ H, FiniteDimensional ℂ S → Formalism.MainNotions.S.IsKStableOn ε σ S →
        FiniteDimensional ℂ
          (sSup {S' : Submodule ℂ H | ∃ Θ : S →ₗ[ℂ] H,
            (∀ (a : Formalism.REAL.KG ε) (v w : S), (w : H) = σ (Formalism.REAL.toMK a) v → Θ w = σ (Formalism.REAL.toMK a) (Θ v)) ∧
              S' = LinearMap.range Θ} : Submodule ℂ H) := by
  intro n ε lam H _ _ _ σ hlam hDS h hh hbig S hSf hSK
  classical
  have hgap : StdGap ε lam := ⟨hlam.1, h, hh, hbig⟩
  have hσ : IsURepOn (UJset ε) σ := hDS.2.2.1
  have hirr : Formalism.MainNotions.S.IsIrredOn (UJset ε) σ := hDS.2.2.2.1
  obtain ⟨S0, hS0⟩ := hDS.2.2.2.2.2.1
  obtain ⟨V, hV, hV0, hVK, -⟩ := exists_datum_of_isKTypeOf hσ hS0
  have hD : IsDerivedOn ε σ (smD ε σ) (smE ε σ) := isDerivedOn_smE hσ
  have hV' : IsKIrrHW ε (smE ε σ) (lowK ε lam) V := hV
  have hc := casOnDatum_of_isDS hDS hgap hD hV' hVK
  have hclos : closGen (smE ε σ) V = ⊤ := data_closGen_eq_top hgap hσ hD hV' hc hVK hirr hV0
  have hE : IsGlRep (smE ε σ) := hD.glRep
  have hU : IsInfUnitary ε (smE ε σ) := isInfUnitary_of_isDerivedOn hσ hD
  have hKU : IsKUnitary ε (smE ε σ) := isKUnitary_of_isInfUnitary hU
  choose T hTf hTG hTk hTmem using fun μ => admissible hE hU hV' hc hgap μ
  haveI : ∀ μ, FiniteDimensional ℂ (T μ) := hTf
  have hKG : ∀ g ∈ Kset ε, ∃ a : Formalism.REAL.KG ε, Formalism.REAL.toMK a = g := by
    intro g hg
    have hg' : g ∈ Set.range (fun a : Formalism.REAL.KG ε => Formalism.REAL.toMK a) := by
      rw [Formalism.REAL.range_toMK]
      exact hg
    obtain ⟨a, ha⟩ := hg'
    exact ⟨a, ha⟩
  have hkfin : ∀ R : Submodule ℂ H, FiniteDimensional ℂ R → (∀ k ∈ Kset ε, ∀ x ∈ R, σ k x ∈ R) →
      R ≤ (genSub (smE ε σ) V).map (smD ε σ).subtype := fun R hRf hRK =>
    data_kfin_le hgap hσ hD hV' hc hVK R (by rw [hclos]; exact le_top) hRf hRK
  have hcomapK : ∀ R : Submodule ℂ H, (∀ k ∈ Kset ε, ∀ x ∈ R, σ k x ∈ R) →
      ∀ k ∈ Kset ε, ∀ v ∈ R.comap (smD ε σ).subtype, ∃ w ∈ R.comap (smD ε σ).subtype, (w : H) = σ k v :=
    fun R hRK k hk v hv => ⟨⟨σ k v, hD.kStable k hk (v : H) v.2⟩, hRK k hk (v : H) hv, rfl⟩
  have hcomapF : ∀ R : Submodule ℂ H, FiniteDimensional ℂ R → R ≤ smD ε σ →
      FiniteDimensional ℂ (R.comap (smD ε σ).subtype) := fun R hRf hRD => by
    haveI := hRf
    exact LinearEquiv.finiteDimensional (Submodule.comapSubtypeEquivOfLe hRD).symm
  have hSK' : ∀ k ∈ Kset ε, ∀ x ∈ S, σ k x ∈ S := hSK
  have hSD : S ≤ smD ε σ := (hkfin S hSf hSK').trans (Submodule.map_subtype_le _ _)
  haveI hSDf : FiniteDimensional ℂ (S.comap (smD ε σ).subtype) := hcomapF S hSf hSD
  have hSDk : IsKStableSub ε (smE ε σ) (S.comap (smD ε σ).subtype) :=
    isKStableSub_of_kStable hσ hD _ hSDf (hcomapK S hSK')
  have hSDc : ∀ c, ∀ v ∈ S.comap (smD ε σ).subtype, smE ε σ c c v ∈ S.comap (smD ε σ).subtype :=
    fun c => hSDk c c rfl
  let P : Set (Fin n → ℝ) :=
    {μ | ∃ w ∈ S.comap (smD ε σ).subtype, w ≠ 0 ∧ ∀ c, smE ε σ c c w = (μ c : ℂ) • w}
  have hPfin : P.Finite := by
    refine (Set.Finite.pi (t := fun c => {r : ℝ | Module.End.HasEigenvalue ((smE ε σ c c).restrict (hSDc c)) (r : ℂ)})
      (fun c => (Module.End.finite_hasEigenvalue _).preimage
        (Complex.ofReal_injective.injOn))).subset ?_
    rintro μ ⟨w, hw, hw0, hμ⟩ c -
    show Module.End.HasEigenvalue ((smE ε σ c c).restrict (hSDc c)) (μ c : ℂ)
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := ⟨w, hw⟩) ⟨?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff]
      exact Subtype.ext (by simpa using hμ c)
    · intro h0
      exact hw0 (congrArg Subtype.val h0)
  refine Submodule.finiteDimensional_of_le (S₂ := ((hPfin.toFinset).sup T).map (smD ε σ).subtype) ?_
  refine sSup_le ?_
  rintro _ ⟨Θ, hΘ, rfl⟩
  haveI := hSf
  have hRK : ∀ k ∈ Kset ε, ∀ x ∈ LinearMap.range Θ, σ k x ∈ LinearMap.range Θ := by
    rintro k hk _ ⟨v, rfl⟩
    obtain ⟨a, rfl⟩ := hKG k hk
    exact ⟨⟨σ (Formalism.REAL.toMK a) v, hSK' _ hk v v.2⟩, hΘ a v _ rfl⟩
  have hRle := hkfin (LinearMap.range Θ) inferInstance hRK
  have hRD : LinearMap.range Θ ≤ smD ε σ := hRle.trans (Submodule.map_subtype_le _ _)
  haveI hRDf : FiniteDimensional ℂ ((LinearMap.range Θ).comap (smD ε σ).subtype) :=
    hcomapF _ inferInstance hRD
  have hRDk : IsKStableSub ε (smE ε σ) ((LinearMap.range Θ).comap (smD ε σ).subtype) :=
    isKStableSub_of_kStable hσ hD _ hRDf (hcomapK _ hRK)
  have hRDG : (LinearMap.range Θ).comap (smD ε σ).subtype ≤ genSub (smE ε σ) V := by
    intro y hy
    obtain ⟨z, hz, hzy⟩ := Submodule.mem_map.1 (hRle (show (y : H) ∈ LinearMap.range Θ from hy))
    have hzy' : z = y := Subtype.ext hzy
    rw [← hzy']
    exact hz
  let f : (S.comap (smD ε σ).subtype) →ₗ[ℂ] (smD ε σ) :=
    LinearMap.codRestrict (smD ε σ) (Θ.comp (Submodule.comapSubtypeEquivOfLe hSD).toLinearMap)
      (fun s => hRD (LinearMap.mem_range_self Θ _))
  have hfv : ∀ s : S.comap (smD ε σ).subtype, ((f s : smD ε σ) : H) = Θ ⟨((s : smD ε σ) : H), s.2⟩ :=
    fun s => rfl
  have hf : ∀ (ν : Fin n → ℝ) (s : S.comap (smD ε σ).subtype),
      (∀ c, smE ε σ c c (s : smD ε σ) = (ν c : ℂ) • (s : smD ε σ)) →
      ∀ c, smE ε σ c c (f s) = (ν c : ℂ) • f s := by
    intro ν s hs
    have hw : Formalism.MainNotions.S.IsWtOn (Formalism.REAL.Kset ε) σ ν ((s : smD ε σ) : H) := (isWtOn_iff hσ hD _ ν).2 hs
    refine (isWtOn_iff hσ hD (f s) ν).1 ?_
    intro θ hθ
    obtain ⟨a, ha⟩ := hKG _ hθ
    have hv := hw θ hθ
    rw [hfv]
    rw [← ha] at hv ⊢
    have h3 := hΘ a ⟨((s : smD ε σ) : H), s.2⟩
      (Complex.exp (((∑ b, ν b * θ b : ℝ) : ℂ) * Complex.I) • ⟨((s : smD ε σ) : H), s.2⟩) hv.symm
    rw [map_smul] at h3
    exact h3.symm
  have hwt : ∀ w ∈ (LinearMap.range Θ).comap (smD ε σ).subtype, w ≠ 0 → ∀ μ,
      IsKHWVec ε (smE ε σ) μ w → μ ∈ hPfin.toFinset := by
    intro y hy hy0 μ hμ
    rw [Set.Finite.mem_toFinset]
    have hyf : y ∈ LinearMap.range f := by
      obtain ⟨v, hv⟩ := LinearMap.mem_range.1 (show (y : H) ∈ LinearMap.range Θ from hy)
      refine ⟨⟨⟨(v : H), hSD v.2⟩, v.2⟩, Subtype.ext ?_⟩
      rw [hfv]
      exact hv
    exact finalA_wt_mem hE hKU _ hSDc f hf hyf hy0 hμ.1
  have hRle' : (LinearMap.range Θ).comap (smD ε σ).subtype ≤ (hPfin.toFinset).sup T :=
    finalA_le_sup hE hU (genSub (smE ε σ) V) T hTk hTmem hPfin.toFinset _ _ rfl hRDf hRDG hRDk hwt
  intro x hx
  exact Submodule.mem_map.2 ⟨⟨x, hRD hx⟩,
    hRle' (show (⟨x, hRD hx⟩ : smD ε σ) ∈ (LinearMap.range Θ).comap (smD ε σ).subtype from hx), rfl⟩
end ReciprocityTheory.ChartRestriction.DS
