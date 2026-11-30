-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.cns_cpt_dec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T14:33:22.128633+00:00
-- url     : https://prove2.me/submissions/98052c09-9d7a-4cef-83d1-9946d2f2bc6f

import Definitions.hex_04.hex_fa.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PieriRules_CartanKType
import Definitions.hex_bd.hex_c9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PieriRules_ExpEntryHasDerivAt
import Definitions.hex_08.hex_f1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PieriRules_StdExpEntryHasDerivAt
import Definitions.hex_9a.hex_02.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Unique
import Definitions.hex_a5.hex_80.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PieriRules_TensRepB
import Definitions.hex_2f.hex_69.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ContinuousRepresentations_URepCompRed
import Definitions.hex_94.hex_4e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Bridge
import Definitions.hex_76.hex_04.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_ConsumerC
import Theorems.hex_6a.hex_33.Thm_ReciprocityTheory_ChartRestriction_DS_cns_kType_iso
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a3.hex_f5.Thm_Formalism_REAL_kOrth
import Theorems.hex_eb.hex_54.Thm_PI_WeylForKWork_DimensionInduction_Good_inner
import Theorems.hex_30.hex_97.Thm_ReciprocityTheory_ChartRestriction_DS_HW_compRed
import Theorems.hex_b0.hex_29.Thm_ReciprocityTheory_ChartRestriction_DS_HW_count_eq_zero_of_orth
import Theorems.hex_18.hex_fc.Thm_ReciprocityTheory_ChartRestriction_DS_HW_count_mem_kSpan_self
import Theorems.hex_54.hex_ec.Thm_ReciprocityTheory_ChartRestriction_DS_HW_count_mem_khwSub_iff
import Theorems.hex_6e.hex_66.Thm_ReciprocityTheory_ChartRestriction_DS_HW_count_not_two_of_finrank_le_one
import Theorems.hex_87.hex_93.Thm_ReciprocityTheory_ChartRestriction_DS_HW_kRepRel
import Theorems.hex_8e.hex_16.Thm_ReciprocityTheory_ChartRestriction_DS_HW_tensKRep_units
import Theorems.hex_3f.hex_5b.Thm_ReciprocityTheory_ChartRestriction_DS_HW_tensOp_apply
import Theorems.hex_0b.hex_3a.Thm_ReciprocityTheory_ChartRestriction_DS_HW_tensTau_coe
import Theorems.hex_8d.hex_27.Thm_ReciprocityTheory_ChartRestriction_DS_HW_tensTau_cont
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
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.HW.tensOp_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.HW.tensTau_coe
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
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {ε : Fin n → Bool} {Λ : Fin n → ℝ} (T : S7.KType ε Λ)
    (ρ : S7.KG ε →* unitary (Matrix (Fin n) (Fin n) ℂ))
    (dρ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ)
    (hc : Continuous (fun k : S7.KG ε => ((ρ k : unitary (Matrix (Fin n) (Fin n) ℂ)) : Matrix (Fin n) (Fin n) ℂ)))
    (hd : ∀ X, inK ε X → ∀ γ : ℝ → S7.KG ε, (∀ t : ℝ, S7.toMK (γ t) = NormedSpace.exp ((t : ℂ) • X)) →
      ∀ i j, HasDerivAt (fun t : ℝ => ((ρ (γ t) : unitary (Matrix (Fin n) (Fin n) ℂ)) :
        Matrix (Fin n) (Fin n) ℂ) i j) (dρ X i j) 0)
    (γw : Fin n → Fin n → ℝ) (hinj : Function.Injective γw)
    (hP1 : ∀ (ν : Fin n → ℝ) (x : PiLp 2 (fun _ : Fin n => T.V)), x ≠ 0 →
      Formalism.REAL.KHighest ε (HW.tensAct (HW.kunits T) (fun a b => dρ (Matrix.single a b 1))) ν x →
      ∃ s, ν = Λ + γw s ∧ HW.KDom ε (Λ + γw s))
    (hP2 : ∀ s, Module.finrank ℂ (HW.khwSub ε (HW.tensAct (HW.kunits T) (fun a b => dρ (Matrix.single a b 1)))
      (Λ + γw s)) ≤ 1)
    (hP3 : ∀ s, HW.KDom ε (Λ + γw s) → ∃ x : PiLp 2 (fun _ : Fin n => T.V), x ≠ 0 ∧
      Formalism.REAL.KHighest ε (HW.tensAct (HW.kunits T) (fun a b => dρ (Matrix.single a b 1))) (Λ + γw s) x)
    (Sm : Finset (Fin n)) (hSm : ∀ s, s ∈ Sm ↔ HW.KDom ε (Λ + γw s))
    (Λs : Fin n → Fin n → ℝ) (hΛs : ∀ s ∈ Sm, Λs s = Λ + γw s) (Ts : ∀ s, S7.KType ε (Λs s)) :
    ∃ j : ∀ s, (Ts s).V →ₗ[ℂ] PiLp 2 (fun _ : Fin n => T.V),
      (∀ s ∈ Sm, ∀ v w, inner ℂ (j s v) (j s w) = inner ℂ v w) ∧
      (∀ s ∈ Sm, ∀ k v, j s ((Ts s).op k v) = HW.tensOp T ρ k (j s v)) ∧
      (∀ s ∈ Sm, ∀ s' ∈ Sm, s ≠ s' → ∀ v v', inner ℂ (j s v) (j s' v') = 0) ∧
      ∀ x, ∃ v : ∀ s, (Ts s).V, x = ∑ s ∈ Sm, j s (v s) := by
  classical
  let R : HW.KRep ε :=
    { V := PiLp 2 (fun _ : Fin n => T.V), τ := HW.tensTau T ρ, cont := HW.tensTau_cont T ρ hc,
      dτ := HW.tensD T dρ, hasDeriv := fun X hX γ hγ => HW.tensD_hasDeriv T ρ dρ hX γ hγ (hd X hX γ hγ) }
  have hRu : R.units = HW.tensAct (HW.kunits T) (fun a b => dρ (Matrix.single a b 1)) :=
    HW.tensKRep_units T ρ dρ hc hd
  have hRop : ∀ k, R.op k = HW.tensOp T ρ k := fun k => rfl
  obtain ⟨hrelR, hunitR⟩ := HW.kRepRel n ε R
  obtain ⟨m, x, μ, hx, horth, htop, -, -, hT⟩ := HW.compRed n ε R
  rw [hRu] at hrelR hunitR hx horth htop hT
  choose idx hidx hdom using fun i => hP1 (μ i) (x i) (hx i).1 (hx i).2
  have hidx_inj : Function.Injective idx := by
    intro i i' hii
    by_contra hne
    have hk : x i ∈ HW.khwSub ε (HW.tensAct (HW.kunits T) (fun a b => dρ (Matrix.single a b 1)))
        (Λ + γw (idx i)) := (HW.count_mem_khwSub_iff _ _ _ _).2 (by rw [← hidx i]; exact (hx i).2)
    have hk' : x i' ∈ HW.khwSub ε (HW.tensAct (HW.kunits T) (fun a b => dρ (Matrix.single a b 1)))
        (Λ + γw (idx i)) := (HW.count_mem_khwSub_iff _ _ _ _).2 (by rw [hii, ← hidx i']; exact (hx i').2)
    exact HW.count_not_two_of_finrank_le_one _ (hP2 (idx i)) hk hk' (hx i).1 (hx i').1
      (horth i i' hne _ (HW.count_mem_kSpan_self _ _ _) _ (HW.count_mem_kSpan_self _ _ _))
  have hpiece : ∀ (ν : Fin n → ℝ) (y : PiLp 2 (fun _ : Fin n => T.V)), y ≠ 0 →
      Formalism.REAL.KHighest ε (HW.tensAct (HW.kunits T) (fun a b => dρ (Matrix.single a b 1))) ν y →
      ∃ k, μ k = ν := by
    intro ν y hy0 hy
    by_contra hno
    push Not at hno
    apply hy0
    refine HW.count_eq_zero_of_orth _ htop y fun k z hz => ?_
    exact Formalism.REAL.kOrth _ n ε _ ν (μ k) y (x k) hrelR hunitR hy (hx k).2 (hno k).symm y
      (HW.count_mem_kSpan_self _ _ _) z hz
  have hsurj : ∀ s ∈ Sm, ∃ i, idx i = s := by
    intro s hs
    obtain ⟨y, hy0, hy⟩ := hP3 s ((hSm s).1 hs)
    obtain ⟨i, hi⟩ := hpiece _ y hy0 hy
    exact ⟨i, hinj (add_left_cancel ((hidx i).symm.trans hi))⟩
  have hmem : ∀ i, idx i ∈ Sm := fun i => (hSm _).2 (hdom i)
  have hj : ∀ s, ∃ js : (Ts s).V →ₗ[ℂ] PiLp 2 (fun _ : Fin n => T.V), s ∈ Sm → ∃ i, idx i = s ∧
      (∀ v, js v ∈ Formalism.REAL.kSpan ε (HW.tensAct (HW.kunits T) (fun a b => dρ (Matrix.single a b 1))) (x i)) ∧
      (∀ y ∈ Formalism.REAL.kSpan ε (HW.tensAct (HW.kunits T) (fun a b => dρ (Matrix.single a b 1))) (x i),
        ∃ v, js v = y) ∧
      (∀ v w, inner ℂ (js v) (js w) = inner ℂ v w) ∧
      (∀ k v, js ((Ts s).op k v) = HW.tensOp T ρ k (js v)) := by
    intro s
    by_cases hs : s ∈ Sm
    · obtain ⟨i, hi⟩ := hsurj s hs
      obtain ⟨Tk, φ, -, hφ, -, -⟩ := hT i
      obtain ⟨ψ, hψ⟩ := cns_kType_iso (show Λs s = μ i by rw [hΛs s hs, hidx i, hi]) (Ts s) Tk
      refine ⟨(Formalism.REAL.kSpan ε (HW.tensAct (HW.kunits T) (fun a b => dρ (Matrix.single a b 1))) (x i)).subtype
        ∘ₗ φ.toLinearEquiv.toLinearMap ∘ₗ ψ.toLinearEquiv.toLinearMap, fun _ => ⟨i, hi, ?_, ?_, ?_, ?_⟩⟩
      · intro v
        exact (φ (ψ v)).2
      · intro y hy
        refine ⟨ψ.symm (φ.symm ⟨y, hy⟩), ?_⟩
        show (φ (ψ (ψ.symm (φ.symm ⟨y, hy⟩)))).1 = y
        rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
      · intro v w
        show inner ℂ (φ (ψ v)).1 (φ (ψ w)).1 =
          inner ℂ v w
        rw [← Submodule.coe_inner, LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map]
      · intro k v
        show (φ (ψ ((Ts s).op k v))).1 = HW.tensOp T ρ k (φ (ψ v)).1
        rw [hψ, hφ, hRop]
    · exact ⟨0, fun h => absurd h hs⟩
  choose j hj using hj
  refine ⟨j, fun s hs => (hj s hs).choose_spec.2.2.2.1, fun s hs => (hj s hs).choose_spec.2.2.2.2,
    fun s hs s' hs' hne v v' => ?_, fun y => ?_⟩
  · obtain ⟨i, hi, hin, -⟩ := hj s hs
    obtain ⟨i', hi', hin', -⟩ := hj s' hs'
    have hii : i ≠ i' := fun h => hne (hi.symm.trans (h ▸ hi'))
    exact horth i i' hii _ (hin v) _ (hin' v')
  · have hy : y ∈ ⨆ i ∈ (univ : Finset (Fin m)),
        Formalism.REAL.kSpan ε (HW.tensAct (HW.kunits T) (fun a b => dρ (Matrix.single a b 1))) (x i) := by
      have e : (⨆ i ∈ (univ : Finset (Fin m)),
          Formalism.REAL.kSpan ε (HW.tensAct (HW.kunits T) (fun a b => dρ (Matrix.single a b 1))) (x i)) =
          ⨆ i, Formalism.REAL.kSpan ε (HW.tensAct (HW.kunits T) (fun a b => dρ (Matrix.single a b 1))) (x i) := by
        simp
      rw [e, htop]
      exact Submodule.mem_top
    obtain ⟨μf, hμf⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ y).1 hy
    have hv : ∀ s, ∃ v : (Ts s).V, s ∈ Sm → ∀ i, idx i = s → j s v = (μf i : PiLp 2 (fun _ : Fin n => T.V)) := by
      intro s
      by_cases hs : s ∈ Sm
      · obtain ⟨i, hi, -, hsur, -⟩ := hj s hs
        obtain ⟨v, hv⟩ := hsur _ (μf i).2
        refine ⟨v, fun _ i' hi' => ?_⟩
        have : i' = i := hidx_inj (hi'.trans hi.symm)
        subst this
        exact hv
      · exact ⟨0, fun h => absurd h hs⟩
    choose v hv using hv
    refine ⟨v, ?_⟩
    rw [← hμf]
    exact Finset.sum_bij (fun a _ => idx a) (fun a _ => hmem a) (fun a _ b _ h => hidx_inj h)
      (fun b hb => let ⟨a, ha⟩ := hsurj b hb; ⟨a, mem_univ _, ha⟩)
      (fun a _ => (hv (idx a) (hmem a) a rfl).symm)
end ReciprocityTheory.ChartRestriction.DS
