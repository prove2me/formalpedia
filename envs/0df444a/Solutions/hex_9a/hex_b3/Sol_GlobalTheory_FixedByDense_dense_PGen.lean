-- Prove2me | solution 1 for GlobalTheory.FixedByDense.dense_PGen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:18:59.91561+00:00
-- url     : https://prove2.me/submissions/55a5df58-f665-4da1-8db5-2ba42cff69e0

import Mathlib
import Definitions.hex_14.hex_27.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantsGenerators
import Definitions.hex_af.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantsIsoOfGenerators
import Definitions.hex_c5.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_ZlWCbInjective
import Definitions.hex_4a.hex_3f.Def_Formalism_SharpRestriction_LevelLetterCocycles_NormLtOneIffToZMod
import Definitions.hex_5d.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvariantsStatementHolds
import Theorems.hex_93.hex_1c.Thm_GlobalTheory_FixedByDense_chiQ_norm
import Theorems.hex_88.hex_20.Thm_GlobalTheory_FixedByDense_chiQ_cont
import Theorems.hex_96.hex_b8.Thm_GlobalTheory_FixedByDense_norm_of_v_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_66.hex_3f.Thm_Formalism_MainNotions_InvariantsGenerators_InvariantsFromGenerators_Cyc_pow_approx
import Theorems.hex_1f.hex_ba.Thm_Formalism_MainNotions_InvariantsGenerators_InvariantsFromGenerators_Cyc_teich
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open GlobalTheory GlobalTheory.FixedByDense
open Formalism.MainNotions Formalism.MainNotions.InvariantsGenerators Formalism.MainNotions.InvariantsGenerators.InvariantsFromGenerators
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.tableLineDegreeTwo Formalism.MainNotions.LocalSituation Topology Filter
variable {l : ℕ} [hl : Fact l.Prime]
namespace GlobalTheory.FixedByDense
theorem _root_.solution (LT : LocTheory) (HW : HWOf LT) (AI : LocAinf l (LT l)) (K LL : FinExt l)
    (hl2 : l ≠ 2) (h : Good K 1 LL) : Dense (PGen (sit LT HW l AI K 1 LL h)) := by
  let W := (HW l).W K 1 LL h
  let P := LT l
  let χ' : ↥(GK K) → ℚ_[l] := fun g => (P.χQ (g : GQ l) : ℚ_[l])
  have hlink : ∀ g : ↥(GK K), algebraMap ↥(OL LL) ↥LL.1 ((W.χΓ (W.resΓ g) : ↥(OL LL))) =
      algebraMap ℚ_[l] ↥LL.1 (χ' g) := fun g => by
    rw [W.χΓ_res g, P.PD_χ K g]
  have hres : ∀ g g' : ↥(GK K), χ' g = χ' g' → W.resΓ g = W.resΓ g' := by
    intro g g' he
    apply W.χΓ_inj
    apply Units.ext
    apply Subtype.val_injective
    have := (hlink g).trans ((congrArg _ he).trans (hlink g').symm)
    exact this
  have hχ1 : χ' 1 = 1 := by simp [χ']
  have hχmul : ∀ a b, χ' (a * b) = χ' a * χ' b := fun a b => by
    simp only [χ', Subgroup.coe_mul, map_mul, Units.val_mul]
  have hχpow : ∀ a (k : ℕ), χ' (a ^ k) = χ' a ^ k := fun a k => by
    simp only [χ', SubgroupClass.coe_pow, map_pow, Units.val_pow_eq_pow_val]
  have hs : W.s = 1 := (HW l).W_s K 1 LL h
  have hp2 : ((LT l).PD K).p ≠ 2 := by rw [P.PD_p K]; exact hl2
  have hgK : W.gamK = W.gam := W.gamK_eq_one hs hp2
  obtain ⟨g₁, hg₁⟩ := W.resΓ_onto W.gam
  have hv : P.v LL (algebraMap ℚ_[l] ↥LL.1 (χ' g₁ - 1)) = 1 := by
    have := W.gam_gen
    rw [hs, ← hg₁, hlink g₁] at this
    rw [map_sub, map_one]
    simpa using this
  have hu : ‖χ' g₁ - 1‖ = (l : ℝ)⁻¹ := norm_of_v_one P LL _ hv
  haveI : CompactSpace ↥(GK K) :=
    isCompact_iff_compactSpace.1 (InfiniteGalois.fixingSubgroup_isClosed K.1).isCompact
  have hχc : Continuous χ' := (chiQ_cont P).comp continuous_subtype_val
  let Pg : Subgroup ↥(GK K) := (Subgroup.closure (insert W.gamK (W.DelF : Set W.Gam))).comap W.resΓ
  have hPg : (Pg : Set ↥(GK K)) = PGen (sit LT HW l AI K 1 LL h) := rfl
  let Q := Pg.topologicalClosure
  have hQc : IsClosed (Q : Set ↥(GK K)) := Pg.isClosed_topologicalClosure
  have hPQ : Pg ≤ Q := Pg.le_topologicalClosure
  have hg1 : g₁ ∈ Pg := by
    change W.resΓ g₁ ∈ Subgroup.closure (insert W.gamK (W.DelF : Set W.Gam))
    rw [hg₁, ← hgK]
    exact Subgroup.subset_closure (Set.mem_insert W.gamK (W.DelF : Set W.Gam))
  have hun : ‖χ' g₁‖ ≤ 1 := (chiQ_norm P _).le
  let uZ : ℤ_[l] := ⟨χ' g₁, hun⟩
  have huZ : ‖uZ - 1‖ = (l : ℝ)⁻¹ := by rw [PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_one]; exact hu
  have happrox : ∀ y : ℤ_[l], ‖y - 1‖ < 1 → ∃ q ∈ Q, χ' q = y := by
    intro y hy
    choose k hk using fun N => Cyc.pow_approx hl2 uZ huZ y hy N
    let x : ℕ → ↥(GK K) := fun N => g₁ ^ (k N)
    have hF : Filter.map x atTop ≤ 𝓟 (Q : Set ↥(GK K)) :=
      Filter.le_principal_iff.2 (Filter.mem_map.2 (Filter.univ_mem' fun N => hPQ (Pg.pow_mem hg1 _)))
    obtain ⟨q, hq, hcl⟩ := hQc.isCompact.exists_clusterPt hF
    refine ⟨q, hq, ?_⟩
    have htend : Tendsto χ' (Filter.map x atTop) (𝓝 (y : ℚ_[l])) := by
      rw [tendsto_map'_iff, Metric.tendsto_atTop]
      intro ε hε
      have hl1 : (l : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hl.out.one_lt)
      obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one hε hl1
      refine ⟨N₀, fun N hN => ?_⟩
      rw [dist_eq_norm]
      have hx : χ' (x N) = ((uZ ^ k N : ℤ_[l]) : ℚ_[l]) := by
        rw [hχpow, PadicInt.coe_pow]
      rw [Function.comp_apply, hx, ← PadicInt.coe_sub, ← PadicInt.norm_def]
      refine lt_of_le_of_lt (hk N) (lt_of_le_of_lt ?_ hN₀)
      rw [zpow_neg, zpow_natCast, ← inv_pow]
      exact pow_le_pow_of_le_one (by positivity) hl1.le (by omega)
    have h2 := hcl.map hχc.continuousAt htend
    exact eq_of_nhds_neBot h2
  change Dense (Pg : Set ↥(GK K))
  rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
  intro g
  rw [← Subgroup.topologicalClosure_coe]
  have hcn : ‖χ' g‖ = 1 := chiQ_norm P _
  let cZ : ℤ_[l] := ⟨χ' g, hcn.le⟩
  obtain ⟨ω, hω, hωc⟩ := Cyc.teich cZ hcn
  have hc0 : χ' g ≠ 0 := by intro h0; rw [h0, norm_zero] at hcn; exact zero_ne_one hcn
  have hωn : ‖(ω : ℚ_[l])‖ = 1 := by
    have : (ω : ℚ_[l]) = χ' g + ((ω : ℚ_[l]) - χ' g) := by ring
    have hlt : ‖(ω : ℚ_[l]) - χ' g‖ < ‖χ' g‖ := by rw [hcn]; exact hωc
    rw [this, Padic.add_eq_max_of_ne (ne_of_gt hlt), max_eq_left hlt.le, hcn]
  let yQ : ℚ_[l] := (ω : ℚ_[l]) / χ' g
  have hyn : ‖yQ‖ ≤ 1 := by simp only [yQ, norm_div, hωn, hcn, div_one, le_refl]
  let yZ : ℤ_[l] := ⟨yQ, hyn⟩
  have hy1 : ‖yZ - 1‖ < 1 := by
    rw [PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_one]
    show ‖(ω : ℚ_[l]) / χ' g - 1‖ < 1
    rw [div_sub_one hc0, norm_div, hcn, div_one]
    exact hωc
  obtain ⟨q, hq, hqy⟩ := happrox yZ hy1
  have hgqχ : χ' (g * q) = ω := by
    rw [hχmul, hqy]
    show χ' g * ((ω : ℚ_[l]) / χ' g) = ω
    field_simp
  have hgq : g * q ∈ Pg := by
    change W.resΓ (g * q) ∈ Subgroup.closure (insert W.gamK (W.DelF : Set W.Gam))
    have hpow : W.resΓ (g * q) ^ (l - 1) = 1 := by
      rw [← map_pow, ← map_one W.resΓ]
      apply hres
      rw [hχpow, hgqχ, hχ1, ← PadicInt.coe_pow, hω, PadicInt.coe_one]
    have hmem : W.resΓ (g * q) ∈ W.DelF :=
      (W.DelF_def _).2 ⟨l - 1, by have := hl.out.two_le; omega, hpow⟩
    exact Subgroup.subset_closure (Set.mem_insert_of_mem _ hmem)
  have := Q.mul_mem (hPQ hgq) (Q.inv_mem hq)
  rwa [mul_inv_cancel_right] at this
end GlobalTheory.FixedByDense
