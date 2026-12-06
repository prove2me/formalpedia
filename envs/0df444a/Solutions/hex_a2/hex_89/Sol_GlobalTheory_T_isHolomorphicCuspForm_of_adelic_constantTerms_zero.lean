-- Prove2me | solution 1 for GlobalTheory.T.isHolomorphicCuspForm_of_adelic_constantTerms_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:03:12.730011+00:00
-- url     : https://prove2.me/submissions/b6fd6fbc-a52c-4f48-9187-3fc6f7c9fe37

import Mathlib
import Definitions.hex_bb.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHolomorphicCuspFormOfAdelicConstantTermsZero
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_09.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHolomorphicCuspFormOfAdelicConstantTermsZeroStatement
import Theorems.hex_d2.hex_3c.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_borelHA
import Theorems.hex_3b.hex_13.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_topGroupHA
import Theorems.hex_3b.hex_6f.Thm_Formalism_L2_Pj_adel_muPin
import Theorems.hex_8c.hex_2f.Thm_Formalism_L2_Pj_pnorm_eq_of_unit
import Theorems.hex_10.hex_95.Thm_GlobalTheory_AdeleCocompact_exists_compact_adele
import Theorems.hex_3a.hex_c1.Thm_GlobalTheory_AdeleDiscrete_exists_nhds_zero_principal_eq_zero
import Theorems.hex_f6.hex_45.Thm_GlobalTheory_AdelicUnitaryTop_lcsc_adelicUnitary
import Theorems.hex_cf.hex_93.Thm_GlobalTheory_AdelicUnitaryTop_locallyCompact_adele
import Theorems.hex_33.hex_f3.Thm_GlobalTheory_FockCompare_RealChart_sqrtMinusD_ne
import Theorems.hex_2e.hex_ba.Thm_GlobalTheory_FockCompare_RealChart_star_sqrtMinusD
import Theorems.hex_c2.hex_9b.Thm_GlobalTheory_HolDict_BackHol_archM_mul
import Theorems.hex_d6.hex_29.Thm_GlobalTheory_HolDict_BackHol_archM_of_fin
import Theorems.hex_8d.hex_df.Thm_GlobalTheory_HolDict_BackHol_continuous_archM
import Theorems.hex_26.hex_88.Thm_GlobalTheory_HolDict_BackHol_holSec_of_isSec
import Theorems.hex_2c.hex_ce.Thm_GlobalTheory_HolDict_BackHol_topGroup
import Theorems.hex_1a.hex_83.Thm_GlobalTheory_HolDict_FdDom_dom_iff_frDoms
import Theorems.hex_3f.hex_e3.Thm_GlobalTheory_HolDict_IntoCusp_bchar_ne
import Theorems.hex_fd.hex_a9.Thm_GlobalTheory_HolDict_IntoCusp_const_mean_eq_zero
import Theorems.hex_0e.hex_4e.Thm_GlobalTheory_HolDict_IntoCusp_det_archM_conj
import Theorems.hex_44.hex_cc.Thm_GlobalTheory_HolDict_IntoCusp_inZe_iff
import Theorems.hex_91.hex_db.Thm_GlobalTheory_HolDict_IntoCusp_lact_flow
import Theorems.hex_2f.hex_a5.Thm_GlobalTheory_HolDict_IntoCusp_lact_mem
import Theorems.hex_8d.hex_cb.Thm_GlobalTheory_HolDict_IntoCusp_rmul_flow
import Theorems.hex_c3.hex_89.Thm_GlobalTheory_HolDict_TransvGroup_exists_equiv
import Theorems.hex_e5.hex_0c.Thm_GlobalTheory_HolDict_TransvGroup_exists_lift
import Theorems.hex_4f.hex_ea.Thm_GlobalTheory_HolDict_TransvGroup_fixes
import Theorems.hex_6d.hex_00.Thm_GlobalTheory_HolDict_TransvGroup_inZe_archM
import Theorems.hex_e0.hex_d2.Thm_GlobalTheory_HolDict_TransvGroup_mem_ZI
import Theorems.hex_ea.hex_52.Thm_GlobalTheory_HolDict_TransvGroup_nilM_ne
import Theorems.hex_89.hex_1a.Thm_GlobalTheory_HolDict_frDoms_open_preconnected_stable
import Theorems.hex_d1.hex_5b.Thm_GlobalTheory_RealLift_exists_real_lift
import Theorems.hex_e7.hex_ab.Thm_GlobalTheory_T_discreteSeriesModel_unitary_irreducible_orthonormal
import Theorems.hex_b7.hex_8c.Thm_GlobalTheory_T_exists_archimedean_lift_unitaryGroupProduct
import Theorems.hex_ce.hex_af.Thm_GlobalTheory_T_flagDomain_frames_eq_gramFrames_unitary
import Theorems.hex_36.hex_e1.Thm_GlobalTheory_TransvMeasure_continuous_proj
import Theorems.hex_e8.hex_80.Thm_GlobalTheory_TransvMeasure_exists_finite_projection_mat
import Theorems.hex_18.hex_22.Thm_GlobalTheory_TransvMeasure_exists_sub_mem_of_isOpen
import Theorems.hex_27.hex_c8.Thm_GlobalTheory_TransvMeasure_measure_ne_top_of_cocompact
import Theorems.hex_af.hex_df.Thm_GlobalTheory_TransvMeasure_proj_smul
import Theorems.hex_3e.hex_05.Thm_GlobalTheory_countable_of_discrete_subgroup
import Theorems.hex_fe.hex_54.Thm_GlobalTheory_exists_isFundamentalDomain_subgroup
import Theorems.hex_bb.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_EmbeddingHermitianPairs_det_flowMat
import Theorems.hex_36.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_FD_EmbeddingHermitianPairs_flowMat_eq
import Theorems.hex_1e.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_FD_EmbeddingHermitianPairs_flowMat_mul
import Theorems.hex_96.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_FD_EmbeddingHermitianPairs_flow_flow
import Theorems.hex_7f.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_FD_FundamentalDomainTranslate_fd_translate
import Theorems.hex_1d.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_FD_TransvectionPeriodicity_flow_real_mem_dom
import Theorems.hex_aa.hex_a0.Thm_ReciprocityTheory_ChartRestriction_G_FD_TransvectionPeriodicity_sec_periodic
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.HolDict.IntoCusp
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FD.EmbeddingHermitianPairs ReciprocityTheory.ChartRestriction.G.FD.TransvectionPeriodicity
theorem archM_mul {D : D7} (V : HSp D) (θ : Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ) (a b : GA D V) :
    archM V θ (a * b) = archM V θ a * archM V θ b := by
  unfold archM
  rw [map_mul, Units.val_mul, Matrix.map_mul]
end GlobalTheory.HolDict.IntoCusp
end
end
section
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.HolDict.TransvGroup
section Ring
variable {A : Type} [CommRing A] {n : ℕ}
end Ring
end GlobalTheory.HolDict.TransvGroup
end
end
section
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.HolDict.TransvGroup
section Main
open GlobalTheory.FockCompare
variable {D : D7}
end Main
end GlobalTheory.HolDict.TransvGroup
end
end
section
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.HolDict.TransvGroup
section Ring
variable {A : Type} [CommRing A] {n : ℕ}
end Ring
end GlobalTheory.HolDict.TransvGroup
end
end
section
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.HolDict.TransvGroup
section Main
open GlobalTheory.FockCompare
variable {D : D7}
end Main
end GlobalTheory.HolDict.TransvGroup
end
end
section
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.HolDict.TransvGroup
section Main
open GlobalTheory.FockCompare
variable {D : D7}
end Main
end GlobalTheory.HolDict.TransvGroup
end
end
section
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.HolDict.TransvGroup
section Main
open GlobalTheory.FockCompare
variable {D : D7}
theorem transvection_group : ∀ (D : D7) (θ : InfFam D) (V : HSp D), IsInfFam θ → ∀ ξ, IsoVec V ξ → (∃ e : Multiplicative (AF D.host.F) ≃ₜ* ZI V ξ, (∀ a, ((e a : ZI V ξ) : GA D V) ∈ GQ V ↔ Multiplicative.toAdd a ∈ Set.range (algebraMap D.host.F (AF D.host.F)))) ∧ IsClosed (ZI V ξ : Set (GA D V)) ∧ (∀ z ∈ ZI V ξ, ∀ τ, InZe (gramAt D V τ) (fun i => tauE D τ (ξ i)) (archM V (θ τ) z)) ∧ (∀ m : D.what₂.Tau → Mt V.rank, (∀ τ, InZe (gramAt D V τ) (fun i => tauE D τ (ξ i)) (m τ)) → ∃ z ∈ ZI V ξ, z ∈ GinfC V ∧ ∀ τ, archM V (θ τ) z = m τ) ∧ ∀ z ∈ ZI V ξ, (matHom V z).1.mulVec (fun i => incA D (ξ i)) = fun i => incA D (ξ i) := by
  intro D θ V hθ ξ h
  haveI : Module.Finite D.host.F D.host.E := Module.Finite.of_restrictScalars_finite ℚ _ _
  haveI : T2Space (HA (AF D.host.F) D.sp.cm.sig V.gram) :=
    (GlobalTheory.AdelicUnitaryTop.lcsc_adelicUnitary D.host.F D.host.E D.sp.cm.sig V.rank V.gram).2.2
  obtain ⟨i, j, hij⟩ := nilM_ne h
  obtain ⟨h1, h2⟩ := exists_equiv (AF D.host.F) D.sp.cm.sig (nilM_sq h) (nilM_adj V ξ) (sig_sqrt D)
    (RealChart.sqrtMinusD_ne D) hij (ZI V ξ) (mem_ZI h)
  exact ⟨h1, h2, fun z hz τ => inZe_archM hθ h hz τ, exists_lift hθ h, fun z hz => fixes h hz⟩
end Main
end GlobalTheory.HolDict.TransvGroup
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.adelicTransvectionSubgroup_eq_adeles_closed : ∀ (D : D7) (θ : InfFam D) (V : HSp D), IsInfFam θ → ∀ ξ, IsoVec V ξ → (∃ e : Multiplicative (AF D.host.F) ≃ₜ* ZI V ξ, (∀ a, ((e a : ZI V ξ) : GA D V) ∈ GQ V ↔ Multiplicative.toAdd a ∈ Set.range (algebraMap D.host.F (AF D.host.F)))) ∧ IsClosed (ZI V ξ : Set (GA D V)) ∧ (∀ z ∈ ZI V ξ, ∀ τ, InZe (gramAt D V τ) (fun i => tauE D τ (ξ i)) (archM V (θ τ) z)) ∧ (∀ m : D.what₂.Tau → Mt V.rank, (∀ τ, InZe (gramAt D V τ) (fun i => tauE D τ (ξ i)) (m τ)) → ∃ z ∈ ZI V ξ, z ∈ GinfC V ∧ ∀ τ, archM V (θ τ) z = m τ) ∧ ∀ z ∈ ZI V ξ, (matHom V z).1.mulVec (fun i => incA D (ξ i)) = fun i => incA D (ξ i) := by
  first | exact @GlobalTheory.HolDict.TransvGroup.transvection_group | exact GlobalTheory.HolDict.TransvGroup.transvection_group | (intros; apply GlobalTheory.HolDict.TransvGroup.transvection_group <;> assumption)
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.HolDict.BackHol
variable {D : D7}
theorem continuous_of_holAd {θ : InfFam D} (hθ : IsInfFam θ) {V : HSp D} {S : D.what₂.Tau → SPar} {M : DSModel V S}
    (hM : HolShape M) {w : D.what₂.Tau → Fin V.rank → ℤ} {φ : GA D V → ℂ} (hφ : HolAd θ M w φ)
    (U : Subgroup (GA D V)) (hU : IsOpen (U : Set (GA D V))) (hl : ∀ k ∈ U, k ∈ GfC V → ∀ g, φ (g * k) = φ g) :
    Continuous φ := by
  classical
  haveI := topGroup V
  obtain ⟨L, hL1, -, hLc, hUG, hLa, -, hdec, hcomm, -⟩ := GlobalTheory.RealLift.exists_real_lift D θ V hθ
  have horth : ∀ τ, OrthFr (gramAt D V τ) (nNeg (M.ε τ)) (x0Mat M τ) := fun τ =>
    ((GlobalTheory.T.discreteSeriesModel_unitary_irreducible_orthonormal D V S M τ).2.2.2 hM).1
  obtain ⟨-, -, hst, hx0⟩ := GlobalTheory.HolDict.frDoms_open_preconnected_stable V.rank D.what₂.Tau (gramAt D V) (fun τ => nNeg (M.ε τ)) (x0Mat M) horth
  rw [continuous_iff_continuousAt]
  intro h
  obtain ⟨f, ⟨P, ⟨hPd, -⟩, hfP⟩, hf⟩ := hφ h
  let A : GA D V → D.what₂.Tau → Mt V.rank := fun g τ => archM V (θ τ) (h⁻¹ * g)
  have hA : Continuous A := continuous_pi fun τ =>
    (continuous_archM V (hθ τ)).comp (continuous_const.mul continuous_id)
  have hAU : ∀ g, A g ∈ UG (gramAt D V) := fun g => hUG _
  have hu : Continuous fun g => L (A g) := hLc.comp_continuous hA hAU
  have ha : Continuous fun g => (L (A g))⁻¹ * (h⁻¹ * g) := hu.inv.mul (continuous_const.mul continuous_id)
  have hafin : ∀ g, (L (A g))⁻¹ * (h⁻¹ * g) ∈ GfC V := by
    intro g
    obtain ⟨a, ha, u, hu, e⟩ := hdec (h⁻¹ * g)
    have e1 : A g = fun τ => archM V (θ τ) u := by
      funext τ
      show archM V (θ τ) (h⁻¹ * g) = _
      rw [e, archM_mul, archM_of_fin V _ ha, one_mul]
    rw [e1, hLa u hu, e, hcomm a ha u hu, inv_mul_cancel_left]
    exact ha
  have hah : (L (A h))⁻¹ * (h⁻¹ * h) ∈ U := by
    have e1 : A h = fun τ => archM V (θ τ) 1 := by
      funext τ
      show archM V (θ τ) (h⁻¹ * h) = _
      rw [inv_mul_cancel]
    rw [e1, hLa 1 (one_mem _)]
    simpa using U.one_mem
  have hN : {g | (L (A g))⁻¹ * (h⁻¹ * g) ∈ U} ∈ 𝓝 h := (hU.preimage ha).mem_nhds hah
  have hx : Continuous fun g => (fun τ => (A g τ * x0Mat M τ : Mt V.rank) : D.what₂.Tau → Fin V.rank → Fin V.rank → ℂ) :=
    continuous_pi fun τ => ((continuous_apply τ).comp hA).matrix_mul continuous_const
  have hmem : ∀ g, (fun τ => (A g τ * x0Mat M τ : Mt V.rank) : D.what₂.Tau → Fin V.rank → Fin V.rank → ℂ) ∈
      frDoms (gramAt D V) (fun τ => nNeg (M.ε τ)) := by
    intro g
    have := hst _ (hAU g) (fun _ => 1) (fun _ => ⟨by simp, fun a c hac => Matrix.one_apply_ne hac.ne'⟩) _ hx0
    simp only [Matrix.mul_one] at this
    exact this
  have hc := hPd.continuousOn.comp_continuous hx hmem
  refine hc.continuousAt.congr ?_
  filter_upwards [hN] with g hg
  have e : g = h * L (A g) * ((L (A g))⁻¹ * (h⁻¹ * g)) := by group
  have e2 : (fun τ => archM V (θ τ) (L (A g))) = A g := funext (hL1 _ (hAU g)).2
  conv_rhs => rw [e, hl _ hg (hafin g), hf _ (hL1 _ (hAU g)).1, e2, hfP _ (hAU g)]
  rfl
end GlobalTheory.HolDict.BackHol
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.HolDict.BackHol
variable {D : D7}
theorem holForm_adel : ∀ (D : D7) (θ : InfFam D) (V : HSp D) (S : D.what₂.Tau → SPar) (M : DSModel V S) (w : D.what₂.Tau → Fin V.rank → ℤ) (r : ℕ) (hr : V.rank = r) (Comp : Type) (X : Comp → ReciprocityTheory.ChartRestriction.G.FD.Data D.host.E r) (la : ∀ k, ReciprocityTheory.ChartRestriction.G.FD.Wt (X k).Ψ r) (dict : GA D V → Σ k, ReciprocityTheory.ChartRestriction.G.FD.Frame (X k).Ψ r) (mu : GA D V → ℂ) (c : Comp → ℂ) (Kf : Subgroup (GA D V)), HolShape M → GoodDict θ M w hr X la dict mu c Kf → ∀ P : FDSec X, (∀ k, (X k).IsBddSec (la k) (P k)) → HolForm θ M w (Kf : Set (GA D V)) (fun _ => 1) (adel V dict (muPin V dict mu c) P) := by
  classical
  intro D θ V S M w r hr Comp X la dict mu c Kf hM G P hP
  have hfd := GlobalTheory.T.flagDomain_frames_eq_gramFrames_unitary D θ V S M w r hr Comp X la dict mu c Kf hM G
  subst hr
  obtain ⟨th, -, hl, hk, -, hdom, -⟩ := G.unif
  obtain ⟨hmul, hnorm, hrat, hunit⟩ := G.muUnit
  have hsec : ∀ k, (X k).IsSec (la k) (P k) := fun k => (hP k).1
  have hinv : ∀ k, ∀ γ ∈ (X k).Γ, ∀ x ∈ (X k).dom, P k (ReciprocityTheory.ChartRestriction.G.FD.lact γ x) = P k x := by
    intro k γ hγ x hx
    rw [(hsec k).2.2 γ hγ x hx, G.chi k γ hγ, one_mul]
  have hlev : ∀ k ∈ Kf, ∀ g, adel V dict (muPin V dict mu c) P (g * k) = adel V dict (muPin V dict mu c) P g := by
    intro k hk' g
    obtain ⟨γ', hγ', he⟩ := hk k hk' g
    rw [adel_muPin, adel_muPin, he, hmul, G.muK k hk', mul_one]
    exact congrArg _ (hinv _ γ' hγ' _ (hdom g))
  have hhol : HolAd θ M w (adel V dict (muPin V dict mu c) P) := by
    obtain ⟨L, -, -, -, hUG, -⟩ := GlobalTheory.RealLift.exists_real_lift D θ V G.inf
    have horth : ∀ τ, OrthFr (gramAt D V τ) (nNeg (M.ε τ)) (x0Mat M τ) := fun τ =>
      ((GlobalTheory.T.discreteSeriesModel_unitary_irreducible_orthonormal D V S M τ).2.2.2 hM).1
    obtain ⟨-, -, hst, hx0⟩ := GlobalTheory.HolDict.frDoms_open_preconnected_stable V.rank D.what₂.Tau (gramAt D V) (fun τ => nNeg (M.ε τ)) (x0Mat M) horth
    have hst' : ∀ u ∈ UG (gramAt D V), ∀ x ∈ frDoms (gramAt D V) (fun τ => nNeg (M.ε τ)),
        (fun τ => (u τ * Matrix.of (x τ) : Mt V.rank)) ∈ frDoms (gramAt D V) (fun τ => nNeg (M.ε τ)) := by
      intro u hu x hx
      have := hst u hu (fun _ => 1) (fun _ => ⟨by simp, fun a c hac => Matrix.one_apply_ne hac.ne'⟩) _ hx
      simp only [Matrix.mul_one] at this
      exact this
    obtain ⟨m, hmu, hw⟩ := G.wt
    intro h
    obtain ⟨γ, -, -, hγ⟩ := G.base.2.2 h
    obtain ⟨e, he, hed, -⟩ := hfd (dict h).1
    have hA : ∀ x ∈ frDoms (gramAt D V) (fun τ => nNeg (M.ε τ)),
        trFr e (fun ρ => archM V (θ ρ) (γ * h)) x ∈ (X (dict h).1).dom := by
      intro x hx
      rw [hed]
      have h1 := hst' _ (hUG (γ * h)) x hx
      have h2 : (fun ρ a b => trFr e (fun ρ => archM V (θ ρ) (γ * h)) x (e ρ) (Fin.cast rfl a) (Fin.cast rfl b)) =
          fun τ => (archM V (θ τ) (γ * h) * Matrix.of (x τ) : Mt V.rank) := by
        funext ρ a b
        simp only [trFr, Equiv.symm_apply_apply, Fin.cast_eq_self]
      rw [h2]
      exact h1
    have hs := holSec_of_isSec (X (dict h).1) (la _) (P _) (hsec _) e (gramAt D V) (fun τ => nNeg (M.ε τ))
      (fun ρ => archM V (θ ρ) (γ * h)) hA m w (fun ρ a => hw _ ρ (e ρ) (he ρ) a)
      (c (dict h).1 * mu h * (∏ ρ, (x0Mat M ρ).det ^ m ρ)⁻¹)
    refine ⟨_, ⟨_, hs, fun _ _ => rfl⟩, fun u hu => ?_⟩
    obtain ⟨γ', hγ', x, hx, hxe⟩ := hγ u hu
    have hxe' : x = trFr e (fun ρ => archM V (θ ρ) (γ * h))
        (fun ρ => (archM V (θ ρ) u * x0Mat M ρ : Mt V.rank)) := by
      funext τ
      have h1 := hxe (e.symm τ) τ (by rw [← he, Equiv.apply_symm_apply])
      rw [archM_mul, Matrix.mul_assoc] at h1
      funext a b
      exact congrFun (congrFun h1 a) b
    have hxd : x ∈ (X (dict h).1).dom := by
      rw [hxe']
      exact hA _ (hst' _ (hUG u) _ hx0)
    have hne : (∏ ρ, (x0Mat M ρ).det ^ m ρ) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun ρ _ => zpow_ne_zero _ (hx0 ρ).1
    have e3 : (∏ ρ, (Matrix.of (archM V (θ ρ) u * x0Mat M ρ : Mt V.rank)).det ^ m ρ) =
        mu u * ∏ ρ, (x0Mat M ρ).det ^ m ρ := by
      rw [hmu u hu, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun ρ _ => ?_
      rw [← mul_zpow, ← Matrix.det_mul]
      rfl
    rw [adel_muPin, hx, hmul]
    show c (dict h).1 * (mu h * mu u) * P (dict h).1 (ReciprocityTheory.ChartRestriction.G.FD.lact γ' x) =
      c (dict h).1 * mu h * (∏ ρ, (x0Mat M ρ).det ^ m ρ)⁻¹ *
        (∏ ρ, (Matrix.of (archM V (θ ρ) u * x0Mat M ρ : Mt V.rank)).det ^ m ρ) *
        P (dict h).1 (trFr e (fun ρ => archM V (θ ρ) (γ * h))
          (fun ρ => (archM V (θ ρ) u * x0Mat M ρ : Mt V.rank)))
    rw [hinv _ γ' hγ' x hxd, ← hxe', e3]
    field_simp
  obtain ⟨U, hU, hUK⟩ := G.levOpen
  have hlU : ∀ k ∈ U, k ∈ GfC V → ∀ g,
      adel V dict (muPin V dict mu c) P (g * k) = adel V dict (muPin V dict mu c) P g :=
    fun k h1 h2 => hlev k (hUK k h1 h2)
  refine ⟨⟨fun γ hγ g => ?_, ⟨U, hU, hlU⟩, continuous_of_holAd G.inf hM hhol U hU hlU⟩, ?_,
    fun k hk' g => by rw [hlev k hk' g, one_mul], hhol⟩
  · obtain ⟨γ', hγ', he⟩ := hl γ hγ g
    rw [adel_muPin, adel_muPin, he, hmul, hrat γ hγ, one_mul]
    exact congrArg _ (hinv _ γ' hγ' _ (hdom g))
  · haveI := G.fin
    choose B hB using fun k => (hP k).2
    obtain ⟨B₀, hB₀⟩ := (Set.finite_range B).bddAbove
    obtain ⟨C, hC⟩ := G.cBdd
    refine ⟨C * B₀, fun g => ?_⟩
    rw [adel_muPin, norm_mul, norm_mul, hnorm, mul_one,
      ← pnorm_eq_of_unit (X (dict g).1) (la (dict g).1) (P (dict g).1) (dict g).2 (hunit g)]
    have h0 : 0 ≤ (X (dict g).1).pnorm (la (dict g).1) (P (dict g).1) (dict g).2 := by
      rw [pnorm_eq_of_unit _ _ _ _ (hunit g)]
      exact norm_nonneg _
    exact mul_le_mul (hC _) ((hB _ _ (hdom g)).trans (hB₀ ⟨_, rfl⟩)) h0 ((norm_nonneg _).trans (hC (dict g).1))
end GlobalTheory.HolDict.BackHol
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.holomorphicAdelicForm_of_boundedSection : ∀ (D : D7) (θ : InfFam D) (V : HSp D) (S : D.what₂.Tau → SPar) (M : DSModel V S) (w : D.what₂.Tau → Fin V.rank → ℤ) (r : ℕ) (hr : V.rank = r) (Comp : Type) (X : Comp → ReciprocityTheory.ChartRestriction.G.FD.Data D.host.E r) (la : ∀ k, ReciprocityTheory.ChartRestriction.G.FD.Wt (X k).Ψ r) (dict : GA D V → Σ k, ReciprocityTheory.ChartRestriction.G.FD.Frame (X k).Ψ r) (mu : GA D V → ℂ) (c : Comp → ℂ) (Kf : Subgroup (GA D V)), HolShape M → GoodDict θ M w hr X la dict mu c Kf → ∀ P : FDSec X, (∀ k, (X k).IsBddSec (la k) (P k)) → HolForm θ M w (Kf : Set (GA D V)) (fun _ => 1) (adel V dict (muPin V dict mu c) P) := by
  first | exact @GlobalTheory.HolDict.BackHol.holForm_adel | exact GlobalTheory.HolDict.BackHol.holForm_adel | (intros; apply GlobalTheory.HolDict.BackHol.holForm_adel <;> assumption)
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.TransvMeasure
variable {D : D7}
theorem exists_finite_projection (V : HSp D) : ∃ p : GA D V →* GA D V, Continuous p ∧ (∀ g, p g ∈ GfC V) ∧
    (∀ g, g * (p g)⁻¹ ∈ GinfC V) ∧ ∀ ξ, ∀ g ∈ ZI V ξ, p g ∈ ZI V ξ := by
  obtain ⟨p, ε, h1, h2, hm⟩ := exists_finite_projection_mat V
  have : IsModuleTopology (AF D.host.F) (AE D) := ⟨rfl⟩
  have : IsTopologicalRing (AE D) := IsModuleTopology.isTopologicalRing (AF D.host.F) _
  have i0 := Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.topGroupHA D.sp.cm.sig V.gram
  have hc : Continuous fun h : GA D V => (matHom V h).1 :=
    Units.continuous_val.comp (continuous_subtype_val (p := (· ∈ HR (AF D.host.F) D.sp.cm.sig V.gram)))
  have hc' : Continuous fun g : GA D V => (matHom V (p g)).1 :=
    (continuous_proj (R := AE D) ε hc).congr fun g => (hm g).symm
  refine ⟨p, ?_, h1, fun g => ?_, fun ξ g hg => ?_⟩
  · have h3 : Continuous fun g : GA D V => matHom V (p g) := by
      refine Units.continuous_iff.2 ⟨hc', (hc'.comp (continuous_inv (G := GA D V))).congr fun g => ?_⟩
      rw [Function.comp_apply, map_inv, map_inv]
    exact continuous_induced_rng.2 h3
  · change finHom V (g * (p g)⁻¹) = 1
    rw [map_mul, map_inv, h2 g, mul_inv_cancel]
  · have : ZI V ξ ≤ (ZI V ξ).comap p := by
      refine (Subgroup.closure_le _).2 ?_
      rintro g ⟨a, ha⟩
      exact Subgroup.subset_closure ⟨ε * a, proj_smul ε a (hm g) ha⟩
    exact this hg
end GlobalTheory.TransvMeasure
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.TransvMeasure
section General
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
theorem exists_fundamentalDomain_subset [SecondCountableTopology G] (Γ : Subgroup G) [DiscreteTopology Γ] {K : Set G}
    (hK : IsClosed K) (hcov : ∀ x : G, ∃ γ ∈ Γ, γ * x ∈ K) (μ : Measure G) :
    ∃ S ⊆ K, IsFundamentalDomain Γ S μ := by
  classical
  have := GlobalTheory.countable_of_discrete_subgroup Γ
  obtain ⟨D, hD, hu, -⟩ := GlobalTheory.exists_isFundamentalDomain_subgroup Γ
  obtain ⟨c, hc⟩ := exists_injective_nat Γ
  let S : Set G := K ∩ ⋃ g : Γ, ((fun y => g • y) ⁻¹' D ∩ ⋂ h : Γ, ⋂ _ : c h < c g, ((fun y => (h⁻¹ * g) • y) ⁻¹' K)ᶜ)
  have hS : ∀ y, y ∈ S ↔ y ∈ K ∧ ∃ g : Γ, g • y ∈ D ∧ ∀ h : Γ, c h < c g → (h⁻¹ * g) • y ∉ K := fun y => by
    simp only [S, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff]
  refine ⟨S, Set.inter_subset_left, IsFundamentalDomain.mk' (MeasurableSet.nullMeasurableSet ?_) fun x => ?_⟩
  · exact hK.measurableSet.inter <| MeasurableSet.iUnion fun g => (measurable_const_smul g hD).inter <|
      MeasurableSet.iInter fun h => MeasurableSet.iInter fun _ => (measurable_const_smul _ hK.measurableSet).compl
  · obtain ⟨d, hd, hdu⟩ := hu x
    have hex : ∃ n, ∃ g : Γ, c g = n ∧ (g⁻¹ * d) • x ∈ K := by
      obtain ⟨γ, hγ, h⟩ := hcov x
      refine ⟨_, d * (⟨γ, hγ⟩ : Γ)⁻¹, rfl, ?_⟩
      rw [_root_.mul_inv_rev, inv_inv, inv_mul_cancel_right]
      exact h
    obtain ⟨g, hg, hgK⟩ := Nat.find_spec hex
    refine ⟨g⁻¹ * d, (hS _).2 ⟨hgK, g, ?_, fun h hh hK' => ?_⟩, fun k hk => ?_⟩
    · rw [smul_smul, mul_inv_cancel_left]; exact hd
    · refine Nat.find_min hex (hg ▸ hh) ⟨h, rfl, ?_⟩
      rwa [smul_smul, mul_assoc, mul_inv_cancel_left] at hK'
    · obtain ⟨hkK, g', h1, h2⟩ := (hS _).1 hk
      rw [smul_smul] at h1
      have e : g' * k = d := hdu _ h1
      have ek : k = g'⁻¹ * d := by rw [← e, inv_mul_cancel_left]
      have hle : Nat.find hex ≤ c g' := Nat.find_min' hex ⟨g', rfl, ek ▸ hkK⟩
      rcases hle.eq_or_lt with h | h
      · rw [ek, hc (hg.trans h)]
      · refine (h2 g (hg ▸ h) ?_).elim
        rw [smul_smul, mul_assoc, e]
        exact hgK
end General
end GlobalTheory.TransvMeasure
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.TransvMeasure
variable {D : D7}
theorem transvection_measure : ∀ (D : D7) (θ : InfFam D) (V : HSp D), IsInfFam θ → ∀ ξ, IsoVec V ξ → (∃ (μ : Measure (ZI V ξ)) (𝓕 : Set (ZI V ξ)), μ.IsHaarMeasure ∧ IsFundamentalDomain ((GQ V).subgroupOf (ZI V ξ)) 𝓕 μ ∧ IsCompact (closure 𝓕)) ∧ (∀ (μ : Measure (ZI V ξ)) (𝓕 : Set (ZI V ξ)), μ.IsHaarMeasure → IsFundamentalDomain ((GQ V).subgroupOf (ZI V ξ)) 𝓕 μ → μ 𝓕 ≠ 0 ∧ μ 𝓕 ≠ ⊤) ∧ ∀ U : Subgroup (GA D V), IsOpen (U : Set (GA D V)) → ∀ z ∈ ZI V ξ, ∃ γ ∈ ZI V ξ, γ ∈ GQ V ∧ ∃ u ∈ ZI V ξ, u ∈ GinfC V ∧ ∃ k ∈ ZI V ξ, k ∈ GfC V ∧ k ∈ U ∧ z = γ * u * k := by
  intro D θ V hθ ξ hξ
  obtain ⟨⟨e, he⟩, -⟩ := GlobalTheory.T.adelicTransvectionSubgroup_eq_adeles_closed D θ V hθ ξ hξ
  have i0 := Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.topGroupHA D.sp.cm.sig V.gram
  have i4 := Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.borelHA D.sp.cm.sig V.gram
  obtain ⟨-, i2, i3⟩ := GlobalTheory.AdelicUnitaryTop.lcsc_adelicUnitary D.host.F D.host.E D.sp.cm.sig V.rank V.gram
  have : LocallyCompactSpace (Multiplicative (AF D.host.F)) := GlobalTheory.AdelicUnitaryTop.locallyCompact_adele _
  have : LocallyCompactSpace (ZI V ξ) := e.toHomeomorph.symm.isClosedEmbedding.locallyCompactSpace
  have : BorelSpace (ZI V ξ) := Subtype.borelSpace _
  have : SecondCountableTopology (ZI V ξ) := TopologicalSpace.Subtype.secondCountableTopology _
  have hd : DiscreteTopology ((GQ V).subgroupOf (ZI V ξ)) := by
    obtain ⟨U, hU, hx⟩ := GlobalTheory.AdeleDiscrete.exists_nhds_zero_principal_eq_zero D.host.F
    refine discreteTopology_of_isOpen_singleton_one ?_
    rw [isOpen_singleton_iff_nhds_eq_pure]
    refine le_antisymm (Filter.le_pure_iff.2 ?_) (pure_le_nhds _)
    have hc : ContinuousAt (fun x : (GQ V).subgroupOf (ZI V ξ) => Multiplicative.toAdd (e.symm x)) 1 :=
      (continuous_toAdd.comp (e.symm.continuous.comp continuous_subtype_val)).continuousAt
    refine Filter.mem_of_superset (hc.preimage_mem_nhds (by simpa using hU)) ?_
    rintro ⟨z, hz⟩ hy
    obtain ⟨a, rfl⟩ := e.surjective z
    obtain ⟨x, hxa⟩ := (he a).1 hz
    have hy' : Multiplicative.toAdd a ∈ U := by simpa using hy
    have h0 : x = 0 := hx x (hxa ▸ hy')
    have : a = 1 := by
      rw [h0, map_zero] at hxa
      exact Multiplicative.toAdd.injective hxa.symm
    subst this
    exact Subtype.ext (map_one e)
  have := GlobalTheory.countable_of_discrete_subgroup ((GQ V).subgroupOf (ZI V ξ))
  obtain ⟨K, hK, hKx⟩ := GlobalTheory.AdeleCocompact.exists_compact_adele D.host.F
  have hK' : IsCompact ((fun a => e (Multiplicative.ofAdd a)) '' K) :=
    hK.image (e.continuous.comp continuous_ofAdd)
  have hcov : ∀ z : ZI V ξ, ∃ γ ∈ (GQ V).subgroupOf (ZI V ξ), γ * z ∈ (fun a => e (Multiplicative.ofAdd a)) '' K := by
    intro z
    obtain ⟨a, rfl⟩ := e.surjective z
    obtain ⟨x, hx⟩ := hKx a.toAdd
    refine ⟨e (Multiplicative.ofAdd (algebraMap _ _ (-x))), (he _).2 ⟨-x, rfl⟩, _, hx, ?_⟩
    beta_reduce
    rw [← map_mul, map_neg, sub_eq_neg_add]
    rfl
  refine ⟨?_, fun μ 𝓕 hμ h𝓕 => ⟨h𝓕.measure_ne_zero (NeZero.ne μ), measure_ne_top_of_cocompact _ hK' hcov μ h𝓕⟩,
    fun U hU z hz => ?_⟩
  · obtain ⟨S, hS, h⟩ := exists_fundamentalDomain_subset _ hK'.isClosed hcov Measure.haar
    exact ⟨Measure.haar, S, inferInstance, h, hK'.closure_of_subset hS⟩
  · obtain ⟨p, hp, h1, h2, h3⟩ := exists_finite_projection V
    let f : Multiplicative (AF D.host.F) →* GA D V := p.comp ((ZI V ξ).subtype.comp e.toMulEquiv.toMonoidHom)
    have hf : Continuous f := hp.comp (continuous_subtype_val.comp e.continuous)
    obtain ⟨a, ha⟩ := e.surjective ⟨z, hz⟩
    obtain ⟨x, hx⟩ := exists_sub_mem_of_isOpen D.host.F (Subgroup.toAddSubgroup' (U.comap f))
      (hU.preimage (hf.comp continuous_ofAdd)) a.toAdd
    set k : ZI V ξ := e (Multiplicative.ofAdd (a.toAdd - algebraMap _ _ x)) with hk
    have hkU : p k ∈ U := hx
    refine ⟨e (Multiplicative.ofAdd (algebraMap _ _ x)), SetLike.coe_mem _, (he _).2 ⟨x, rfl⟩,
      k * (p k)⁻¹, mul_mem k.2 (inv_mem (h3 ξ _ k.2)), h2 _, p k, h3 ξ _ k.2, h1 _, hkU, ?_⟩
    rw [mul_assoc, inv_mul_cancel_right, hk, ← Subgroup.coe_mul, ← map_mul, ← ofAdd_add, add_sub_cancel,
      ofAdd_toAdd, ha]
end GlobalTheory.TransvMeasure
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.transvectionSubgroup_cocompact_haar_fundamentalDomain : ∀ (D : D7) (θ : InfFam D) (V : HSp D), IsInfFam θ → ∀ ξ, IsoVec V ξ → (∃ (μ : Measure (ZI V ξ)) (𝓕 : Set (ZI V ξ)), μ.IsHaarMeasure ∧ IsFundamentalDomain ((GQ V).subgroupOf (ZI V ξ)) 𝓕 μ ∧ IsCompact (closure 𝓕)) ∧ (∀ (μ : Measure (ZI V ξ)) (𝓕 : Set (ZI V ξ)), μ.IsHaarMeasure → IsFundamentalDomain ((GQ V).subgroupOf (ZI V ξ)) 𝓕 μ → μ 𝓕 ≠ 0 ∧ μ 𝓕 ≠ ⊤) ∧ ∀ U : Subgroup (GA D V), IsOpen (U : Set (GA D V)) → ∀ z ∈ ZI V ξ, ∃ γ ∈ ZI V ξ, γ ∈ GQ V ∧ ∃ u ∈ ZI V ξ, u ∈ GinfC V ∧ ∃ k ∈ ZI V ξ, k ∈ GfC V ∧ k ∈ U ∧ z = γ * u * k := by
  first | exact @GlobalTheory.TransvMeasure.transvection_measure | exact GlobalTheory.TransvMeasure.transvection_measure | (intros; apply GlobalTheory.TransvMeasure.transvection_measure <;> assumption)
end
section
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.HolDict.IntoCusp
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FD.EmbeddingHermitianPairs ReciprocityTheory.ChartRestriction.G.FD.TransvectionPeriodicity
set_option maxHeartbeats 1000000
theorem isHolCusp_of_zCusp : ∀ (D : D7) (θ : InfFam D) (V : HSp D) (S : D.what₂.Tau → SPar) (M : DSModel V S) (w : D.what₂.Tau → Fin V.rank → ℤ) (r : ℕ) (hr : V.rank = r) (Comp : Type) (X : Comp → ReciprocityTheory.ChartRestriction.G.FD.Data D.host.E r) (la : ∀ k, ReciprocityTheory.ChartRestriction.G.FD.Wt (X k).Ψ r) (dict : GA D V → Σ k, ReciprocityTheory.ChartRestriction.G.FD.Frame (X k).Ψ r) (mu : GA D V → ℂ) (c : Comp → ℂ) (Kf : Subgroup (GA D V)), HolShape M → GoodDict θ M w hr X la dict mu c Kf → ∀ P : FDSec X, (∀ k, (X k).IsBddSec (la k) (P k)) → ZCusp V (adel V dict (muPin V dict mu c) P) → IsHolCusp X la P := by
  intro D θ V S M w r hr Comp X la dict mu c Kf hM hG P hP hZ k
  have hF := GlobalTheory.T.holomorphicAdelicForm_of_boundedSection D θ V S M w r hr Comp X la dict mu c Kf hM hG P hP
  obtain ⟨e, he, -, -⟩ := GlobalTheory.HolDict.FdDom.dom_iff_frDoms D θ V S M w r hr Comp X la dict mu c Kf hM hG k
  subst hr
  haveI : IsTopologicalGroup (GA D V) := by
    haveI : IsModuleTopology (AF D.host.F) (AF D.host.F ⊗[D.host.F] D.host.E) := ⟨rfl⟩
    haveI : IsTopologicalRing (AF D.host.F ⊗[D.host.F] D.host.E) := IsModuleTopology.isTopologicalRing (AF D.host.F) _
    exact inferInstanceAs (IsTopologicalGroup (HR (AF D.host.F) D.sp.cm.sig V.gram))
  refine ⟨hP k, fun ξ hξ x hx => ?_⟩
  set φ := adel V dict (muPin V dict mu c) P with hφ
  have hGm : (X k).Gm = -V.gramᵀ := (hG.model k).1
  obtain ⟨th, -, -, -, -, hdom, hsurj, -⟩ := hG.unif
  obtain ⟨g, γ₀, hγ₀, b, hb, hg⟩ := hsurj k x hx
  obtain ⟨γ, hγ, hfr, hu⟩ := hG.base.2.2 g
  have hy := hdom g
  unfold FrAt at hfr
  rw [hg] at hfr hu hy
  simp only at hfr hu hy
  set y := rmul (lact γ₀ x) b with hydef
  set η : Fin V.rank → D.host.E := (γ₀ : Matrix (Fin V.rank) (Fin V.rank) D.host.E) *ᵥ ξ with hη
  have hη0 : herm (X k).Gm η η = 0 := by rw [hη, ((X k).Γ_stab γ₀ hγ₀).1, hξ.2.1]
  have hiso : IsoVec V η := by
    refine ⟨fun h0 => hξ.2.2 ?_, ?_⟩
    · have : ((γ₀⁻¹ : GL (Fin V.rank) D.host.E) : Matrix (Fin V.rank) (Fin V.rank) D.host.E) *ᵥ η = ξ := by
        rw [hη, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
      rw [← this, h0, Matrix.mulVec_zero]
    · rw [← neg_eq_zero, ← hη0, hGm]
      simp only [herm, dotProduct, mulVec, Matrix.neg_apply, transpose_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
      have : (D.sp.cm.sig : D.host.E →+* D.host.E) (η a') = cc (η a') := rfl
      rw [this]
      ring
  have hZe : ∀ ρ (m : Mt V.rank), InZe (gramAt D V ρ) (fun i => tauE D ρ (η i)) m ↔
      ∃ s : ℝ, m = (X k).flowMat η (e ρ) s := by
    intro ρ m
    rw [← inZe_iff (X k) hGm η (e ρ) m, he ρ]
    rfl
  obtain ⟨L, hL1, -, hLc, hLm, hLi, -, -, hcomm, -⟩ := GlobalTheory.T.exists_archimedean_lift_unitaryGroupProduct D θ V hG.inf
  obtain ⟨-, -, hZa, hZb, -⟩ := GlobalTheory.T.adelicTransvectionSubgroup_eq_adeles_closed D θ V hG.inf η hiso
  obtain ⟨⟨μ, 𝓕, hμ, h𝓕, -⟩, hfin, hdec⟩ := GlobalTheory.T.transvectionSubgroup_cocompact_haar_fundamentalDomain D θ V hG.inf η hiso
  obtain ⟨ex, hex, -⟩ := hG.wt
  set f : ((X k).Ψ → ℝ) → ℂ := fun s => P k ((X k).flow ξ (fun τ => (s τ : ℂ)) x) with hf
  set C₀ : ℂ := c k * mu g * bchar (la k) b with hC₀
  have hC₀ne : C₀ ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (hG.cNe k) ?_) (bchar_ne (X k) (la k) hb)
    rw [← norm_ne_zero_iff, hG.muUnit.2.1 g]
    exact one_ne_zero

  have key : ∀ (s : (X k).Ψ → ℝ), ∀ v ∈ GinfC V, (∀ ρ, archM V (θ ρ) v = (X k).flowMat η (e ρ) (s (e ρ))) →
      φ (v * (γ * g)) = C₀ * f s := by
    intro s v hv hvs
    have hu' : (γ * g)⁻¹ * v * (γ * g) ∈ GinfC V := by
      have := (MonoidHom.normal_ker (finHom V)).conj_mem v hv (γ * g)⁻¹
      rwa [inv_inv] at this
    obtain ⟨γ', hγ', x', hd, hx'⟩ := hu _ hu'
    have e1 : v * (γ * g) = γ * (g * ((γ * g)⁻¹ * v * (γ * g))) := by group
    have e2 : γ * g * ((γ * g)⁻¹ * v * (γ * g)) = v * (γ * g) := by group
    have e3 : x' = (X k).flow η (fun τ => (s τ : ℂ)) y := by
      funext τ
      obtain ⟨ρ, rfl⟩ := e.surjective τ
      have h1 := hx' ρ (e ρ) (he ρ)
      have h2 := hfr ρ (e ρ) (he ρ)
      rw [e2, archM_mul, hvs] at h1
      show mat x' (e ρ) = (X k).flowMat η (e ρ) (s (e ρ)) * mat y (e ρ)
      rw [h1, h2, Matrix.mul_assoc]
      rfl
    have e4 : mu ((γ * g)⁻¹ * v * (γ * g)) = 1 := by
      rw [hex _ hu']
      refine Finset.prod_eq_one fun ρ _ => ?_
      rw [det_archM_conj, hvs, det_flowMat _ hη0, _root_.one_zpow]
    have hxs : (X k).flow ξ (fun τ => (s τ : ℂ)) x ∈ (X k).dom := flow_real_mem_dom (X k) hξ.2.1 s x hx
    have hys : (X k).flow η (fun τ => (s τ : ℂ)) y ∈ (X k).dom := flow_real_mem_dom (X k) hη0 s y hy
    rw [e1, hF.aut.left γ hγ, hφ, adel_muPin, hd, hG.muUnit.1, e4, e3]
    simp only
    rw [(hP k).1.2.2 γ' hγ' _ hys, hG.chi k γ' hγ', hydef, ← rmul_flow, hη, ← lact_flow (X k) hγ₀,
      (hP k).1.2.1 _ (lact_mem (X k) hγ₀ hxs) b hb, (hP k).1.2.2 γ₀ hγ₀ _ hxs, hG.chi k γ₀ hγ₀, hC₀, hf]
    ring

  set m : ((X k).Ψ → ℝ) → D.what₂.Tau → Mt V.rank := fun s ρ => (X k).flowMat η (e ρ) (s (e ρ)) with hm
  have hmU : ∀ s, m s ∈ UG (gramAt D V) := by
    intro s
    obtain ⟨z, -, -, hz⟩ := hZb (m s) fun ρ => (hZe ρ _).2 ⟨_, rfl⟩
    have := hLm z
    rwa [funext hz] at this
  have hmc : Continuous m := by
    refine continuous_pi fun ρ => ?_
    simp only [hm, flowMat_eq]
    fun_prop
  have hιc : Continuous fun s => L (m s) := hLc.comp_continuous hmc hmU

  obtain ⟨U₀, hU₀, hlev⟩ := hF.aut.level
  let U : Subgroup (GA D V) := U₀.comap (MulAut.conj (γ * g)⁻¹).toMonoidHom
  have hUo : IsOpen (U : Set (GA D V)) := by
    have : Continuous fun a : GA D V => (γ * g)⁻¹ * a * (γ * g)⁻¹⁻¹ := (continuous_const.mul continuous_id).mul continuous_const
    exact hU₀.preimage this
  have hval : ∀ z ∈ ZI V η, ∃ t : (X k).Ψ → ℝ, ∀ s, φ (z * (L (m s) * (γ * g))) = C₀ * f (t + s) := by
    intro z hz
    obtain ⟨q, -, hq, u, huZ, huI, a, -, haF, haU, rfl⟩ := hdec U hUo z hz
    choose t ht using fun ρ => (hZe ρ _).1 (hZa u huZ ρ)
    refine ⟨fun τ => t (e.symm τ), fun s => ?_⟩
    obtain ⟨hI, hA⟩ := hL1 _ (hmU s)
    have e1 : q * u * a * (L (m s) * (γ * g)) = q * ((u * L (m s) * (γ * g)) * ((γ * g)⁻¹ * a * (γ * g)⁻¹⁻¹)) := by
      rw [mul_assoc (q * u) a, ← mul_assoc a, hcomm a haF _ hI]
      group
    rw [e1, hF.aut.left q hq, hlev ((γ * g)⁻¹ * a * (γ * g)⁻¹⁻¹) haU ((MonoidHom.normal_ker (infHom V)).conj_mem a haF _)]
    refine key _ _ (mul_mem huI hI) fun ρ => ?_
    rw [archM_mul, hA, ht, hm]
    simp only
    rw [flowMat_mul _ hη0]
    simp
  have hper : ∀ p ∈ (X k).periods (la k), ∀ s, f (p + s) = f s := by
    intro p hp s
    have h1 : (X k).flow ξ (fun τ => ((p + s) τ : ℂ)) x =
        (X k).flow ξ (fun τ => (p τ : ℂ)) ((X k).flow ξ (fun τ => (s τ : ℂ)) x) := by
      rw [flow_flow (X k) hξ.2.1]
      congr 1
      funext τ
      simp
    simp only [hf]
    rw [h1]
    exact sec_periodic (X k) (la k) (P k) (hP k).1 hξ.1 hξ.2.1 hp _ (flow_real_mem_dom (X k) hξ.2.1 s x hx)
  unfold Data.fj
  split_ifs with h1 h2
  swap
  · rfl
  swap
  · rfl
  obtain ⟨-, hD, -, hDf⟩ := h2.choose_spec
  obtain ⟨hμ0, hμt⟩ := hfin μ 𝓕 hμ h𝓕
  obtain ⟨C, hC⟩ := hF.bdd
  haveI : BorelSpace (GA D V) := ⟨rfl⟩
  haveI : IsFiniteMeasure (μ.restrict 𝓕) := ⟨by rw [Measure.restrict_apply_univ]; exact hμt.lt_top⟩
  haveI : IsFiniteMeasure (volume.restrict h2.choose) := ⟨by rw [Measure.restrict_apply_univ]; exact hDf⟩
  have h0 : C₀ * ∫ s in h2.choose, f s = 0 := by
    refine const_mean_eq_zero (volume.restrict h2.choose) (μ.restrict 𝓕) (by rwa [Measure.restrict_apply_univ])
      (fun s z => φ ((z : GA D V) * (L (m s) * (γ * g)))) ?_ C (fun _ _ => hC _) (fun s => hZ η hiso μ 𝓕 hμ h𝓕 _) _ ?_
    · exact hF.aut.cont.comp ((continuous_subtype_val.comp continuous_snd).mul
        ((hιc.comp continuous_fst).mul continuous_const))
    · intro z
      obtain ⟨t, ht⟩ := hval z z.2
      simp only [ht]
      rw [integral_const_mul, FundamentalDomainTranslate.fd_translate _ _ hD f hper t]
  have h3 := (mul_eq_zero.1 h0).resolve_left hC₀ne
  simp only [Pi.zero_apply, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, mul_zero, Complex.exp_zero, mul_one]
  exact mul_eq_zero_of_right _ h3
end GlobalTheory.HolDict.IntoCusp
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (θ : InfFam D) (V : HSp D) (S : D.what₂.Tau → SPar) (M : DSModel V S) (w : D.what₂.Tau → Fin V.rank → ℤ) (r : ℕ) (hr : V.rank = r) (Comp : Type) (X : Comp → ReciprocityTheory.ChartRestriction.G.FD.Data D.host.E r) (la : ∀ k, ReciprocityTheory.ChartRestriction.G.FD.Wt (X k).Ψ r) (dict : GA D V → Σ k, ReciprocityTheory.ChartRestriction.G.FD.Frame (X k).Ψ r) (mu : GA D V → ℂ) (c : Comp → ℂ) (Kf : Subgroup (GA D V)), HolShape M → GoodDict θ M w hr X la dict mu c Kf → ∀ P : FDSec X, (∀ k, (X k).IsBddSec (la k) (P k)) → ZCusp V (adel V dict (muPin V dict mu c) P) → IsHolCusp X la P := by
  first | exact @GlobalTheory.HolDict.IntoCusp.isHolCusp_of_zCusp | exact GlobalTheory.HolDict.IntoCusp.isHolCusp_of_zCusp | (intros; apply GlobalTheory.HolDict.IntoCusp.isHolCusp_of_zCusp <;> assumption)
