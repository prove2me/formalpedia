-- Prove2me | solution 1 for CompanionTheory.RgExh.Dec.L.SA.assembly_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T16:40:35.795898+00:00
-- url     : https://prove2.me/submissions/18218459-a9d2-4b1e-b9ab-1dba559f58c4

import Definitions.hex_d5.hex_89.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_DecayAssembly_EnormAddSqLe
import Definitions.hex_dc.hex_72.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_DecayAssembly_ChainGen
import Definitions.hex_dc.hex_ab.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_DecayAssembly_Source
import Definitions.hex_3e.hex_31.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_DecayAssembly_HasCharPath
import Theorems.hex_e5.hex_7f.Thm_CompanionTheory_RgExh_Dec_L_SA_hasChar_path
import Theorems.hex_f3.hex_90.Thm_CompanionTheory_D_DSIC_lift_apply
import Theorems.hex_f4.hex_8b.Thm_CompanionTheory_RgExh_Dec_L_SA_ae_lint_span
import Theorems.hex_22.hex_49.Thm_CompanionTheory_RgExh_Dec_L_SA_chain_span
import Theorems.hex_55.hex_f8.Thm_CompanionTheory_RgExh_Dec_L_SA_cont_span
import Theorems.hex_65.hex_bf.Thm_CompanionTheory_RgExh_Dec_L_SA_dom_span
import Theorems.hex_c2.hex_1b.Thm_CompanionTheory_RgExh_Dec_L_SA_gen_mem
import Theorems.hex_13.hex_b2.Thm_CompanionTheory_RgExh_Dec_L_SA_line_deriv
import Theorems.hex_e6.hex_59.Thm_CompanionTheory_RgExh_Dec_L_SA_lint_span
import Theorems.hex_13.hex_b7.Thm_CompanionTheory_RgExh_Dec_L_SA_source_gen
import Theorems.hex_7c.hex_de.Thm_CompanionTheory_RgExh_Dec_L_SA_wv_length
import Theorems.hex_db.hex_28.Thm_CompanionTheory_RgExh_Dec_L_SA_wv_succ
import Theorems.hex_cd.hex_5c.Thm_CompanionTheory_RgExh_Dec_L_SA_wv_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_bd.hex_e6.Thm_ReciprocityTheory_ChartRestriction_DS_S7_continuous_toM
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
attribute [local simp] CompanionTheory.D.DSIC.lift_apply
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
open Finset MeasureTheory Matrix
open scoped ENNReal InnerProductSpace
open CompanionTheory CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.L CompanionTheory.RgExh.Dec.L.SA
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec ReciprocityTheory.ChartRestriction.DS
namespace CompanionTheory.RgExh.Dec.L.SA
theorem _root_.solution : Assembly := by
  intro hSC hAbs hGeo hLF hHaar hPoly hRR hLR hKR hGr hPk
  intro _ n ε H _ _ _ σ D E hK χ ss hU hSq hChar hN
  have hXc : HasChar (path ⟨D, E, hK.gl⟩ χ ss) (pathEnd χ ss) := hasChar_path hSC _ χ ss hChar
  obtain ⟨m, A, τ, c₁, R₀, C, hc₁, hgrad, hτc, hτK, hline, hτadd, hcover, hhs, hcontr⟩ := hGeo n ε
  choose ν hν using fun j => hHaar n ε (A j) (hgrad j)
  choose p hpm hp using fun j => hPoly n ε (path ⟨D, E, hK.gl⟩ χ ss) (pathEnd χ ss) (A j) hXc (hgrad j)
  obtain ⟨M, hM⟩ := hGr n ε H σ D E hK χ ss hU hSq
  apply hPk n ε H σ D E hK χ ss hU
  intro i u

  have hexp : ∀ j t, ReciprocityTheory.ChartRestriction.DS.inUJ ε (aT (A j) t) := fun j t => by
    obtain ⟨y, hy⟩ := hline j 1 t
    have hm : ReciprocityTheory.ChartRestriction.DS.inUJ ε (S7.toM (y : S7.UJ ε)) := (y : S7.UJ ε).2
    rw [hy] at hm
    simpa [show S7.toM (1 : S7.UJ ε) = 1 from rfl] using hm

  have hgline : ∀ j (q : (D × List (Fin n)) × (path ⟨D, E, hK.gl⟩ χ ss).V) (x : S7.UJ ε),
      Continuous fun t : ℝ => gen σ D E hK.gl χ ss q (S7.toM x * aT (A j) t) := fun j q x =>
    continuous_iff_continuousAt.mpr fun t =>
      (line_deriv hRR hK χ ss hU (A j) (hgrad j).1 (hexp j) q.1 q.2 (S7.toM x) x.2 t).continuousAt
  have hcontS : ∀ f ∈ SS σ D E hK.gl χ ss, Continuous fun g : S7.UJ ε => f (S7.toM g) :=
    cont_span (gen σ D E hK.gl χ ss) (fun g : S7.UJ ε => S7.toM g)
      (fun q => (hKR n ε H σ D E hK χ ss hU q.1 q.2).1)
  have hdomS : ∀ f ∈ SS σ D E hK.gl χ ss, ∃ (T : Finset (Matrix (Fin n) (Fin n) ℂ → ℂ)) (Cf : ℝ),
      (∀ h ∈ T, h ∈ SS σ D E hK.gl χ ss) ∧ ∀ (g : S7.UJ ε) (k k' : S7.KG ε),
        ‖f (S7.toMK k * S7.toM g * S7.toMK k')‖ ^ 2 ≤ Cf * ∑ h ∈ T, ‖h (S7.toM g)‖ ^ 2 := by
    intro f hf
    obtain ⟨T, Cf, hTS, hb⟩ := dom_span (gen σ D E hK.gl χ ss)
      (fun b : S7.UJ ε × S7.KG ε × S7.KG ε => S7.toMK b.2.1 * S7.toM b.1 * S7.toMK b.2.2)
      (fun b : S7.UJ ε × S7.KG ε × S7.KG ε => S7.toM b.1)
      (fun q => by
        obtain ⟨T, Cf, h⟩ := (hKR n ε H σ D E hK χ ss hU q.1 q.2).2
        exact ⟨T, Cf, fun b => h b.1 b.2.1 b.2.2⟩) f hf
    exact ⟨T, Cf, hTS, fun g k k' => hb (g, k, k')⟩
  have hchainS : ∀ f ∈ SS σ D E hK.gl χ ss, ∀ j, ∃ (f₀ : Matrix (Fin n) (Fin n) ℂ → ℂ)
      (T : Finset (Matrix (Fin n) (Fin n) ℂ → ℂ)), Chain ε (SS σ D E hK.gl χ ss) (A j) ((p j).roots.toFinset) f f₀ ∧
        (∀ h ∈ T, h ∈ SS σ D E hK.gl χ ss) ∧ ∀ x : PSub ε (A j), 0 ≤ τ j x →
          ‖f₀ (S7.toM (x : S7.UJ ε))‖ ≤ Real.exp (-τ j x) * ∑ h ∈ T, ‖h (S7.toM (x : S7.UJ ε))‖ := by
    intro f hf j
    set zs := (p j).roots.toList with hzs
    have hQ := chain_span (gen σ D E hK.gl χ ss) ε (A j) (τ j) zs.length (fun k => zs[(k : ℕ)]'k.isLt)
      (fun q => by
        refine ⟨fun k => famP σ D E hK.gl χ ss q.1 (wv (path ⟨D, E, hK.gl⟩ χ ss) (A j) zs q.2 (k : ℕ)),
          fun k => gen_mem σ D E hK.gl χ ss _ _, ?_, ?_, ?_⟩
        · show famP σ D E hK.gl χ ss q.1 (wv _ (A j) zs q.2 (Fin.last zs.length : ℕ)) = _
          rw [Fin.val_last, wv_length]
          rfl
        · intro k g t hg
          have hd := line_deriv hRR hK χ ss hU (A j) (hgrad j).1 (hexp j) q.1
            (wv (path ⟨D, E, hK.gl⟩ χ ss) (A j) zs q.2 ((k : ℕ) + 1)) g hg t
          rw [wv_succ _ (A j) zs q.2 k k.isLt, map_add, map_smul] at hd
          simpa only [Fin.val_succ, Fin.val_castSucc, LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul] using hd
        · obtain ⟨m', Y, v, hY, hpu⟩ := hp j q.2
          obtain ⟨T, hTS, hT⟩ := source_gen hLR hK χ ss hU (A j) (τ j) C (hcontr j) q.1 m' Y v hY
          refine ⟨T, hTS, fun x hx => ?_⟩
          have e : wv (path ⟨D, E, hK.gl⟩ χ ss) (A j) zs q.2 ((0 : Fin (zs.length + 1)) : ℕ) =
              ∑ k, actM (path ⟨D, E, hK.gl⟩ χ ss) (Y k) (v k) := by
            rw [Fin.val_zero, hzs, wv_zero _ (A j) (p j) (hpm j) q.2, hpu]
          show ‖famP σ D E hK.gl χ ss q.1 (wv (path ⟨D, E, hK.gl⟩ χ ss) (A j) zs q.2
            ((0 : Fin (zs.length + 1)) : ℕ)) (S7.toM (x : S7.UJ ε))‖ ≤ _
          rw [e]
          exact hT x hx) f hf
    obtain ⟨F, hFS, hFl, hFd, T, hTS, hT⟩ := hQ
    refine ⟨F 0, T, ⟨zs.length, fun k => zs[(k : ℕ)]'k.isLt, F, fun k => ?_, hFS, hFl, rfl, hFd⟩, hTS, hT⟩
    exact Multiset.mem_toFinset.mpr (Multiset.mem_toList.mp (List.getElem_mem _))
  have hqualS : ∀ f ∈ SS σ D E hK.gl χ ss, ∀ j, ∀ᵐ (x : PSub ε (A j)) ∂(ν j), (∫⁻ t in Set.Ioi (0 : ℝ),
      ‖f (S7.toM (x : S7.UJ ε) * aT (A j) t)‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (2 * (rhoA (A j) + 1) * t))) < ⊤ := by
    intro f hf j
    refine ae_lint_span (gen σ D E hK.gl χ ss) (ν j) (volume.restrict (Set.Ioi (0 : ℝ)))
      (fun (x : PSub ε (A j)) (t : ℝ) => S7.toM (x : S7.UJ ε) * aT (A j) t)
      (fun t => ENNReal.ofReal (Real.exp (2 * (rhoA (A j) + 1) * t))) ?_ ?_ f hf
    · intro f' hf' x
      have hc := cont_span (gen σ D E hK.gl χ ss) (fun t : ℝ => S7.toM (x : S7.UJ ε) * aT (A j) t)
        (fun q => hgline j q (x : S7.UJ ε)) f' hf'
      exact ((continuous_enorm.comp hc).measurable.pow_const 2).mul
        (Measurable.ennreal_ofReal (by fun_prop)) |>.aemeasurable
    · intro q
      have h := hN (A j) (muPar ε (A j) (ν j)) (hgrad j) ⟨ν j, rfl, hν j⟩ q.2
      simp only [NSet, Set.mem_ofPred_eq] at h
      have h2 : ∀ᵐ y ∂((ν j).map Subtype.val), lineInt ε (famP σ D E hK.gl χ ss q.1 q.2) (A j) (-rhoA (A j) - 1) y < ⊤ :=
        h q.1
      have h3 := ae_of_ae_map measurable_subtype_coe.aemeasurable h2
      filter_upwards [h3] with x hx
      have e : ∀ t : ℝ, -2 * (-rhoA (A j) - 1) * t = 2 * (rhoA (A j) + 1) * t := fun t => by ring
      simp only [lineInt, e] at hx
      exact hx
  have hlevelS : ∀ f ∈ SS σ D E hK.gl χ ss, LevelF ε f (-M) := by
    intro f hf
    have hhs : Continuous fun g : S7.UJ ε => Formalism.REAL.hs (S7.toM g) := by
      unfold Formalism.REAL.hs
      have := S7.continuous_toM ε
      fun_prop
    exact lint_span (gen σ D E hK.gl χ ss) Measure.haar (fun g : S7.UJ ε => S7.toM g)
      (fun g => ENNReal.ofReal (Formalism.REAL.hs (S7.toM g) ^ (-M)))
      (fun f' hf' => (((continuous_enorm.comp (hcontS f' hf')).measurable.pow_const 2).mul
        (hhs.measurable.pow_const (-M)).ennreal_ofReal).aemeasurable)
      (fun q => hM q.1 q.2) f hf
  have key := hAbs n ε (SS σ D E hK.gl χ ss) m A ν τ (fun j => rhoA (A j)) (fun j => (p j).roots.toFinset) M c₁ R₀ C
    hc₁ (fun j => hLF n ε (A j) (ν j) (τ j) (hgrad j) (hν j) (hτc j) (fun x t y hy => hτadd j x t y hy))
    hτc hτK (fun j x t => by obtain ⟨y, hy⟩ := hline j x t; exact ⟨y, hy, hτadd j x t y hy⟩)
    hcover hhs hcontS hdomS hchainS hqualS hlevelS
  exact key _ (gen_mem σ D E hK.gl χ ss i u)
end CompanionTheory.RgExh.Dec.L.SA
