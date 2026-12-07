-- Prove2me | solution 1 for GlobalTheory.TwistHaar.integral_fundamentalDomain_eq_iterated
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-07T02:33:58.693682+00:00
-- url     : https://prove2.me/submissions/2c287089-234c-4b78-9524-0c29bd1c9097

import Mathlib
import Definitions.hex_44.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHomSpaceDualIsotropicMiddleDecompositionStatement
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_c1.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralHomFundamentalDomainIsotropicSplitCoords
import Theorems.hex_b9.hex_c3.Thm_GlobalTheory_MixModel_lattice_Mx
import Theorems.hex_f6.hex_e8.Thm_GlobalTheory_Size_measure_dom
import Theorems.hex_21.hex_fe.Thm_GlobalTheory_T_exists_homSpace_dual_isotropic_middle_decomposition
import Theorems.hex_73.hex_c5.Thm_GlobalTheory_TwistHaar_isAddFundamentalDomain_prod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwistHaar
open scoped Pointwise
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (V V' W : HSp D) (r : ℕ) (C : Matrix (Fin V.rank) (Fin r) D.host.E) (B : Matrix (Fin V.rank) (Fin V'.rank) D.host.E), IsIsoSplit V V' C B → ∀ C' : Matrix (Fin V.rank) (Fin r) D.host.E, adj D C * V.gram * C' = 1 → adj D C' * V.gram * C' = 0 → adj D C' * V.gram * B = 0 → ∀ (μ : Measure (Mx D W.rank r)) (𝓨 : Set (Mx D W.rank r)), IsCovolOne (ratMx D W.rank r) μ 𝓨 → ∀ (μV : Measure (WO V W)) (𝓕V : Set (WO V W)), μV.IsAddHaarMeasure → IsAddFundamentalDomain (ratL W V) 𝓕V μV → ∀ (μ' : Measure (WO V' W)) (𝓕' : Set (WO V' W)), μ'.IsAddHaarMeasure → IsAddFundamentalDomain (ratL W V') 𝓕' μ' → ∃ κ : ℝ, 0 < κ ∧ (∀ H : WO V W → ℂ, Continuous H → (∃ b : ℝ, ∀ w, ‖H w‖ ≤ b) → (∀ γ ∈ ratL W V, ∀ w, H (γ + w) = H w) → ∫ w in 𝓕V, H w ∂μV = κ • ∫ t in 𝓨, ∫ y in 𝓨, ∫ x in 𝓕', H (isoPart V W C' t + isoPart V W C y + midPart V V' W B x) ∂μ' ∂μ ∂μ) := by
  intro D V V' W r C B hs C' h1 h2 h3 μ 𝓨 hY μV 𝓕V hμV hFV μ' 𝓕' hμ' hF'
  obtain ⟨e, he, hrat⟩ := GlobalTheory.T.exists_homSpace_dual_isotropic_middle_decomposition D V V' W r C B hs C' h1 h2 h3
  obtain ⟨a1, a2, a3, a4, a5, -⟩ := GlobalTheory.MixModel.lattice_Mx D W.rank r
  obtain ⟨b1, b2, b3, b4, b5, -⟩ := GlobalTheory.MixModel.lattice_Mx D W.rank V'.rank
  obtain ⟨c1, c2, c3, c4, c5, -⟩ := GlobalTheory.MixModel.lattice_Mx D W.rank V.rank
  have : BorelSpace (Mx D W.rank r) := ⟨rfl⟩
  have : BorelSpace (WO V' W) := ⟨rfl⟩
  have : BorelSpace (WO V W) := ⟨rfl⟩
  have : DiscreteTopology (ratMx D W.rank r) := a5
  have : DiscreteTopology (ratL W V') := b5
  have : DiscreteTopology (ratL W V) := c5
  have cA : Countable (ratMx D W.rank r) := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  have cB : Countable (ratL W V') := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  have : μ.IsAddHaarMeasure := hY.1

  set Γ' : AddSubgroup (Mx D W.rank r × Mx D W.rank r × WO V' W) :=
    (ratMx D W.rank r).prod ((ratMx D W.rank r).prod (ratL W V')) with hΓ'
  have hmem : ∀ p, e p ∈ ratL W V ↔ p ∈ Γ' := by
    rintro ⟨t, y, x⟩
    rw [hrat]
    simp [Γ', AddSubgroup.mem_prod]
  have : Countable Γ' := Function.Injective.countable
    (f := fun g : Γ' => ((⟨(g : Mx D W.rank r × Mx D W.rank r × WO V' W).1, (AddSubgroup.mem_prod.1 g.2).1⟩ :
        ratMx D W.rank r),
      (⟨(g : Mx D W.rank r × Mx D W.rank r × WO V' W).2.1, (AddSubgroup.mem_prod.1 (AddSubgroup.mem_prod.1 g.2).2).1⟩ :
        ratMx D W.rank r),
      (⟨(g : Mx D W.rank r × Mx D W.rank r × WO V' W).2.2, (AddSubgroup.mem_prod.1 (AddSubgroup.mem_prod.1 g.2).2).2⟩ :
        ratL W V')))
    fun g h hgh => by
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at hgh
      exact Subtype.ext (Prod.ext hgh.1 (Prod.ext hgh.2.1 hgh.2.2))
  set P : Measure (Mx D W.rank r × Mx D W.rank r × WO V' W) := μ.prod (μ.prod μ') with hP
  have hT : IsAddFundamentalDomain Γ' (𝓨 ×ˢ (𝓨 ×ˢ 𝓕')) P :=
    isAddFundamentalDomain_prod hY.2.1 (isAddFundamentalDomain_prod hY.2.1 hF')
  set m : Measure (WO V W) := P.map e with hm
  have : (μ.prod μ').IsAddHaarMeasure := inferInstance
  have : P.IsAddHaarMeasure := inferInstance
  have : m.IsAddHaarMeasure := e.isAddHaarMeasure_map P
  have : VAddInvariantMeasure Γ' (Mx D W.rank r × Mx D W.rank r × WO V' W) P :=
    ⟨fun g s _ => measure_preimage_add P (g : Mx D W.rank r × Mx D W.rank r × WO V' W) s⟩
  set c : NNReal := μV.addHaarScalarFactor m with hcdef
  have hc : μV = c • m := Measure.isAddLeftInvariant_eq_smul μV m
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hc
    exact (NeZero.ne μV) hc
  have hac : m ≪ μV := fun s hs0 => by
    rw [hc, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at hs0
    exact (mul_eq_zero.1 hs0).resolve_left (by simpa using hc0)
  have hFm : IsAddFundamentalDomain (ratL W V) 𝓕V m := hFV.mono hac
  have hemeas : Measurable e := e.continuous.measurable
  have hpre : IsAddFundamentalDomain Γ' (e ⁻¹' 𝓕V) P := by
    refine hFm.preimage_of_equiv (f := e) (MeasurePreserving.quasiMeasurePreserving ⟨hemeas, rfl⟩)
      (e := fun g => ⟨e.symm g, (hmem _).1 (by simpa using g.2)⟩) ⟨fun g h hgh => ?_, fun g => ?_⟩ fun g x => ?_
    · exact Subtype.ext (e.symm.injective (congrArg Subtype.val hgh))
    · exact ⟨⟨e g, (hmem g).2 g.2⟩, Subtype.ext (by simp)⟩
    · change e (e.symm g + x) = (g : WO V W) + e x
      rw [map_add, ContinuousAddEquiv.apply_symm_apply]
  have hfin : μ' 𝓕' ≠ ⊤ := (GlobalTheory.Size.measure_dom hμ' hF').2
  have : IsFiniteMeasure (μ.restrict 𝓨) := ⟨by rw [Measure.restrict_apply_univ, hY.2.2]; exact ENNReal.one_lt_top⟩
  have : IsFiniteMeasure (μ'.restrict 𝓕') := ⟨by rw [Measure.restrict_apply_univ]; exact hfin.lt_top⟩
  refine ⟨(c : ℝ), NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc0), fun H hH hb hper => ?_⟩
  obtain ⟨b, hb⟩ := hb
  have hmeasH : Measurable (fun p => H (e p)) := (hH.comp e.continuous).measurable
  have step1 : ∫ w in 𝓕V, H w ∂μV = (c : ℝ) • ∫ w in 𝓕V, H w ∂m := by
    have : μV = (c : ENNReal) • m := by rw [hc]; rfl
    rw [this, Measure.restrict_smul, integral_smul_measure, ENNReal.coe_toReal]
  have step2 : ∫ w in 𝓕V, H w ∂m = ∫ p in e ⁻¹' 𝓕V, H (e p) ∂P :=
    (e.toHomeomorph.toMeasurableEquiv.measurableEmbedding).setIntegral_map H 𝓕V
  have step3 : ∫ p in e ⁻¹' 𝓕V, H (e p) ∂P = ∫ p in 𝓨 ×ˢ (𝓨 ×ˢ 𝓕'), H (e p) ∂P :=
    hpre.setIntegral_eq hT (f := fun p => H (e p)) fun g p => by
      change H (e ((g : Mx D W.rank r × Mx D W.rank r × WO V' W) + p)) = H (e p)
      rw [map_add]
      exact hper _ ((hmem g).2 g.2) _
  have r1 : (μ.prod (μ.prod μ')).restrict (𝓨 ×ˢ (𝓨 ×ˢ 𝓕')) =
      (μ.restrict 𝓨).prod ((μ.restrict 𝓨).prod (μ'.restrict 𝓕')) :=
    ((congrArg (Measure.prod (μ.restrict 𝓨)) (Measure.prod_restrict 𝓨 𝓕')).trans
      (Measure.prod_restrict 𝓨 (𝓨 ×ˢ 𝓕'))).symm
  have step4 : ∫ p in 𝓨 ×ˢ (𝓨 ×ˢ 𝓕'), H (e p) ∂P = ∫ t in 𝓨, ∫ y in 𝓨, ∫ x in 𝓕',
      H (isoPart V W C' t + isoPart V W C y + midPart V V' W B x) ∂μ' ∂μ ∂μ := by
    refine (congrArg (fun ν => ∫ p, H (e p) ∂ν) r1).trans ?_
    refine (integral_prod _ (Integrable.of_bound hmeasH.aestronglyMeasurable b
      (Filter.Eventually.of_forall fun p => hb _))).trans ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    refine (integral_prod (fun q => H (e (t, q))) (Integrable.of_bound
      (hmeasH.comp measurable_prodMk_left).aestronglyMeasurable b (Filter.Eventually.of_forall fun p => hb _))).trans ?_
    simp only [he]
  exact step1.trans (congrArg (fun z : ℂ => (c : ℝ) • z) ((step2.trans step3).trans step4))
