-- Prove2me | solution 1 for GlobalTheory.TorsionAbscissa.norm_abscissa_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:40:05.763743+00:00
-- url     : https://prove2.me/submissions/6d76bcb1-f4bf-46ca-af16-fe43850264d0

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_d7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Cval
import Definitions.hex_ac.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralJAndAlgebraicData
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_88.hex_65.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeierstrassPTorsionIntegralAndDistinctMod
import Definitions.hex_69.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionPointPadicAbscissaNormLeOne
import Theorems.hex_a4.hex_47.Thm_GlobalTheory_TorsionAbscissa_Rel_map_iff
import Theorems.hex_5f.hex_89.Thm_GlobalTheory_TorsionAbscissa_Rel_variableChange
import Theorems.hex_07.hex_15.Thm_GlobalTheory_TorsionAbscissa_multiples
import Theorems.hex_1b.hex_35.Thm_GlobalTheory_TorsionAbscissa_rel_lattice
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_57.hex_c0.Thm_GlobalTheory_CurveAlgebraic_weierstrassP_mem
import Theorems.hex_a0.hex_9f.Thm_GlobalTheory_HasRationalTorsion_variableChange
import Theorems.hex_e2.hex_2c.Thm_GlobalTheory_TorsionIntegral_multiples
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk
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
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.TorsionAbscissa
namespace GlobalTheory.TorsionAbscissa
theorem _root_.solution (p : ℕ) [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) (L : PeriodPair)
    (h2 : L.g₂ ∈ Qbar) (h3 : L.g₃ ∈ Qbar) (C : WeierstrassCurve.VariableChange ℂ_[p])
    (W : WeierstrassCurve ℂ_[p])
    (hW : W = C • (⟨0, 0, 0, lamC lam (-L.g₂ / 4), lamC lam (-L.g₃ / 4)⟩ : WeierstrassCurve ℂ_[p]))
    (a1 : ‖W.a₁‖ ≤ 1) (a2 : ‖W.a₂‖ ≤ 1) (a3 : ‖W.a₃‖ ≤ 1) (a4 : ‖W.a₄‖ ≤ 1) (a6 : ‖W.a₆‖ ≤ 1)
    {n : ℕ} (hn : 0 < n) (hnp : Nat.Coprime n p) {t : ℂ} (ht : t ∉ L.lattice)
    (hnt : (n : ℂ) * t ∈ L.lattice) :
    ‖((C.u⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) ^ 2 * (lamC lam (L.weierstrassP t) - C.r)‖ ≤ 1 := by
  let O : ValuationSubring ℂ_[p] := (NormedField.valuation (K := ℂ_[p])).valuationSubring
  have hO : ∀ x : ℂ_[p], x ∈ O ↔ ‖x‖ ≤ 1 := fun x => by
    simp only [O, Valuation.mem_valuationSubring_iff, NormedField.valuation_apply]
    exact_mod_cast Iff.rfl
  rw [← hO] at a1 a2 a3 a4 a6 ⊢
  have hXQ : ∀ k : ℕ, hX L (k * t) ∈ Qbar := fun k => by
    unfold hX
    split_ifs with h
    · exact one_mem _
    · refine (GlobalTheory.CurveAlgebraic.weierstrassP_mem L h2 h3 hn h ?_).1
      rw [mul_left_comm, ← nsmul_eq_mul]
      exact nsmul_mem hnt k
  have hZQ : ∀ k : ℕ, hZ L (k * t) ∈ Qbar := fun k => by
    unfold hZ
    split_ifs
    exacts [zero_mem _, one_mem _]
  let XQ : ℕ → Qbar := fun k => ⟨_, hXQ k⟩
  let ZQ : ℕ → Qbar := fun k => ⟨_, hZQ k⟩
  have q2 : -L.g₂ / 4 ∈ Qbar := div_mem (neg_mem h2) (ofNat_mem _ 4)
  have q3 : -L.g₃ / 4 ∈ Qbar := div_mem (neg_mem h3) (ofNat_mem _ 4)
  let V : WeierstrassCurve Qbar := ⟨0, 0, 0, ⟨_, q2⟩, ⟨_, q3⟩⟩
  have hV : V.map lam = ⟨0, 0, 0, lamC lam (-L.g₂ / 4), lamC lam (-L.g₃ / 4)⟩ := by
    ext <;> simp [V, lamC, q2, q3]
  have hrQ : ∀ k, Rel V (XQ (k + 1)) (ZQ (k + 1)) (XQ 1) (ZQ 1) (XQ (k + 2)) (ZQ (k + 2))
      (XQ k) (ZQ k) := fun k => by
    rw [← Rel.map_iff (f := (Qbar.val : Qbar →+* ℂ)) (RingHom.injective _)]
    have := rel_lattice L (((k + 1 : ℕ) : ℂ) * t) (w := ((1 : ℕ) : ℂ) * t) (by simpa using ht)
    rw [show ((k + 1 : ℕ) : ℂ) * t + ((1 : ℕ) : ℂ) * t = ((k + 2 : ℕ) : ℂ) * t by push_cast; ring,
      show ((k + 1 : ℕ) : ℂ) * t - ((1 : ℕ) : ℂ) * t = (k : ℂ) * t by push_cast; ring] at this
    exact this
  let X : ℕ → ℂ_[p] := fun k => ((C.u⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) ^ 2 * (lam (XQ k) - C.r * lam (ZQ k))
  let Z : ℕ → ℂ_[p] := fun k => lam (ZQ k)
  have hin : ∀ k : ℕ, (k : ℂ) * t ∈ L.lattice → Z k = 0 ∧ X k ≠ 0 := fun k h => by
    have e1 : XQ k = 1 := Subtype.ext (if_pos h)
    have e2 : ZQ k = 0 := Subtype.ext (if_pos h)
    simp [X, Z, e1, e2]
  have hout : ∀ k : ℕ, (k : ℂ) * t ∉ L.lattice → Z k = 1 := fun k h => by
    have e2 : ZQ k = 1 := Subtype.ext (if_neg h)
    simp [Z, e2]
  have ht1 : ((1 : ℕ) : ℂ) * t ∉ L.lattice := by simpa using ht
  have hX1 : ((C.u⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) ^ 2 * (lamC lam (L.weierstrassP t) - C.r) = X 1 := by
    have e1 : (XQ 1 : ℂ) = L.weierstrassP t := (if_neg ht1).trans (by simp)
    have e2 : lam (ZQ 1) = 1 := hout 1 ht1
    simp only [X, e2, mul_one, ← e1, lamC, dif_pos (XQ 1).2]
  rw [hX1]
  by_contra hx
  have hx0 : X 1 ≠ 0 := fun h => hx (h ▸ O.zero_mem)
  obtain ⟨hs, hs0⟩ := ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.1
    ((O.inv_mem_nonunits_iff).2 (Or.inr hx))
  have c2 : (2 : ℂ_[p]) ∈ O := ofNat_mem O 2
  have c4 : (4 : ℂ_[p]) ∈ O := ofNat_mem O 4
  obtain ⟨a, ha, ra⟩ := (multiples O W
    (add_mem (pow_mem a1 2) (mul_mem c4 a2)) (add_mem (mul_mem c2 a4) (mul_mem a1 a3))
    (add_mem (pow_mem a3 2) (mul_mem c4 a6))
    (sub_mem (add_mem (sub_mem (add_mem (mul_mem (pow_mem a1 2) a6) (mul_mem (mul_mem c4 a2) a6))
      (mul_mem (mul_mem a1 a3) a4)) (mul_mem a2 (pow_mem a3 2))) (pow_mem a4 2))
    X Z (fun k hk => by
      by_cases h : (k : ℂ) * t ∈ L.lattice
      · exact absurd hk (hin k h).2
      · rw [hout k h]; exact one_ne_zero)
    (hin 0 (by simp)).1
    (fun k => by
      rw [hW, ← hV]
      exact ((Rel.map_iff lam.injective V ..).2 (hrQ k)).variableChange C)
    ⟨_, hs⟩ (by rw [hout 1 ht1]; exact (inv_mul_cancel₀ hx0).symm)
    ((IsLocalRing.residue_eq_zero_iff _).2 hs0) n).1
  rw [(hin n hnt).1] at ra
  have ha0 : a = 0 := by simpa [hx0, (hin n hnt).2] using ra
  have hn1 : ‖(n : ℂ_[p])‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
    exact Padic.norm_natCast_eq_one_iff.2 hnp.symm
  have hm : (n : ℂ_[p])⁻¹ ∈ O := by rw [hO, norm_inv, hn1, inv_one]
  have hu : (n : O) * ⟨_, hm⟩ = 1 := by
    apply Subtype.ext
    simp [hn.ne']
  have := congrArg (IsLocalRing.residue O) hu
  rw [ha0, map_zero] at ha
  rw [map_mul, map_natCast, pow_eq_zero_iff two_ne_zero |>.1 ha.symm, zero_mul, map_one] at this
  exact zero_ne_one this
end GlobalTheory.TorsionAbscissa
