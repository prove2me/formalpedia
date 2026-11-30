-- Prove2me | solution 1 for GlobalTheory.LatticeIndex.latidx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:54:24.330131+00:00
-- url     : https://prove2.me/submissions/ca9466c7-4d25-426a-aab8-418fbc2a9f85

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_24.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IndexRangeMatrix
import Theorems.hex_ed.hex_fe.Thm_GlobalTheory_LatticeIndex_index_part
import Theorems.hex_21.hex_0e.Thm_GlobalTheory_LatticeIndex_HasMax_unique
import Theorems.hex_7a.hex_08.Thm_GlobalTheory_LatticeIndex_HasMax_mul
import Theorems.hex_38.hex_b5.Thm_GlobalTheory_LatticeIndex_hasMax_span
import Theorems.hex_ad.hex_0b.Thm_GlobalTheory_LatticeIndex_HasMax_pow
import Theorems.hex_3a.hex_2c.Thm_GlobalTheory_LatticeIndex_hasMax_prod
import Theorems.hex_da.hex_a4.Thm_GlobalTheory_LatticeIndex_detSet_Ln
import Theorems.hex_6f.hex_b4.Thm_GlobalTheory_LatticeIndex_detSet_La
import Theorems.hex_81.hex_58.Thm_GlobalTheory_LatticeIndex_det_p
import Theorems.hex_56.hex_63.Thm_GlobalTheory_LatticeIndex_valV_integral
import Theorems.hex_86.hex_71.Thm_GlobalTheory_LatticeIndex_valV_nat
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_80.hex_f4.Thm_GlobalTheory_FamGerm_Pt1_Transl_mul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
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
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PlaceInt
open GlobalTheory GlobalTheory.LatticeIndex
namespace GlobalTheory.LatticeIndex
theorem _root_.solution (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (c : Coeff l)
    (n : ℕ) (Λ : GenLat E n) (N M ℓ : ℕ) (_ : Λ.Unimod) (hL : Λ.LevOK N M) (hl : ℓ.Prime) (A : Adapt Λ N ℓ) :
    ((Algebra.norm ℤ A.q.det).natAbs ^ (Dw.p + Dw.q)).factorization ℓ = (Λ.mIdx N (Dw.p + Dw.q)).factorization ℓ ∧
    Λ.mIdx N (Dw.p + Dw.q) ≠ 0 ∧ ∀ (β : c.F), β ≠ 0 → BetaIs (Dw := Dw) c Λ β → ∀ (T : CDVR) (io : c.F →+* T.Fr),
    ¬ IsUnit (ℓ : T.V) → vV T.V (io (∏ τ : E →+* ℂ, embK c τ A.p.det ^ Dw.mult τ)) = vV T.V (io β) ∧ A.p.det ≠ 0 := by
  obtain ⟨hi1, hi2⟩ := index_part Λ N M ℓ hL hl A (Dw.p + Dw.q)
  refine ⟨hi1, hi2, fun β hβ hB T io hl' => ?_⟩
  have hN : N ≠ 0 := hL.1.pos.ne'
  let w' := (valV T.V).comap io
  let wt : (E →+* ℂ) → Valuation E _ := fun τ => (valV T.V).comap (io.comp (embF c τ))
  have hw' : ∀ r : 𝓞 c.F, w' (algebraMap (𝓞 c.F) c.F r) ≤ 1 := fun r =>
    valV_integral T ((RingOfIntegers.isIntegral_coe r).map_of_comp_eq (RingHom.id ℤ) io (RingHom.ext_int _ _))
  have hwt : ∀ τ, ∀ r : 𝓞 E, wt τ (algebraMap (𝓞 E) E r) ≤ 1 := fun τ r =>
    valV_integral T ((RingOfIntegers.isIntegral_coe r).map_of_comp_eq (RingHom.id ℤ) (io.comp (embF c τ))
      (RingHom.ext_int _ _))
  have hnat : ∀ τ, ∀ {k : ℕ}, Nat.Coprime k ℓ → wt τ (k : E) = 1 := fun τ k hk => by
    show valV T.V (io (embF c τ (k : E))) = 1
    rw [map_natCast, map_natCast]
    exact valV_nat T hk hl'
  have hLa : ∀ τ, HasMax w' (Submodule.span (𝓞 c.F) (embF c τ '' detSet Λ.La)) (wt τ A.ga.det)⁻¹ := by
    intro τ
    obtain ⟨_, hle, ⟨y, hy, hyeq⟩⟩ := detSet_La A (wt τ) (hwt τ) (hnat τ A.cop)
    refine hasMax_span hw' ?_ ⟨embF c τ y, ⟨y, hy, rfl⟩, hyeq⟩
    rintro _ ⟨d, hd, rfl⟩
    exact hle d hd
  have hLn : ∀ τ, HasMax w' (Submodule.span (𝓞 c.F) (embF c τ '' detSet Λ.Ln))
      (wt τ (algebraMap (𝓞 E) E A.g.det)) := by
    intro τ
    obtain ⟨hle, hmem⟩ := detSet_Ln A (wt τ) (hwt τ) (hnat τ A.cop₁)
    refine hasMax_span hw' ?_ ⟨embF c τ _, ⟨_, hmem, rfl⟩, rfl⟩
    rintro _ ⟨d, hd, rfl⟩
    exact hle d hd
  have hbeta : HasMax w' (Submodule.span (𝓞 c.F) {β}) (w' β) :=
    hasMax_span hw' (fun y hy => by rw [Set.mem_singleton_iff.mp hy]) ⟨β, rfl, rfl⟩
  have hL1 := hbeta.mul (hasMax_prod hw' Finset.univ _ _ fun τ => (hLa τ).pow hw' (Dw.mult τ))
  have hR1 := hasMax_prod hw' Finset.univ _ _ fun τ => (hLn τ).pow hw' (Dw.mult τ)
  unfold BetaIs idealAt at hB
  rw [hB] at hL1
  have heq := hL1.unique hR1
  have hdet := det_p A hN
  have hpt : ∀ τ, wt τ (algebraMap (𝓞 E) E A.p.det) =
      wt τ A.ga.det * wt τ (algebraMap (𝓞 E) E A.g.det) := by
    intro τ
    have := congrArg (wt τ) hdet
    rw [map_mul, map_pow, hnat τ A.cop₁, one_pow, mul_one, map_mul, map_mul, map_pow, hnat τ A.cop, one_pow,
      one_mul] at this
    exact this
  have hD0 : ∀ τ, wt τ A.ga.det ≠ 0 := fun τ => (detSet_La A (wt τ) (hwt τ) (hnat τ A.cop)).1
  have hinv : ∏ τ, ((wt τ A.ga.det)⁻¹) ^ (Dw.mult τ) = (∏ τ, (wt τ A.ga.det) ^ (Dw.mult τ))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    simp_rw [inv_pow]
  rw [hinv, mul_inv_eq_iff_eq_mul₀ (Finset.prod_ne_zero_iff.mpr fun τ _ => pow_ne_zero _ (hD0 τ))] at heq
  have key : valV T.V (io (∏ τ, embK c τ A.p.det ^ Dw.mult τ)) = valV T.V (io β) := by
    rw [map_prod, map_prod]
    simp_rw [map_pow]
    change ∏ τ, (wt τ (algebraMap (𝓞 E) E A.p.det)) ^ (Dw.mult τ) = w' β
    simp_rw [hpt, mul_pow]
    rw [Finset.prod_mul_distrib, heq, mul_comm]
  refine ⟨?_, ?_⟩
  · unfold vV
    rw [key]
  · intro h0
    have hD : A.ga.det ≠ 0 := by
      have h1 : (Matrix.of fun i b => IsCMField.complexConj E (A.ga b i)) * A.ga = 1 := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.of_apply]
        rw [A.unitary i j, Matrix.one_apply]
      intro h0
      have := congrArg Matrix.det h1
      rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
      exact zero_ne_one this
    have := congrArg Matrix.det A.prod
    rw [Matrix.det_smul, Fintype.card_fin, ← RingHom.mapMatrix_apply, ← RingHom.map_det, Matrix.det_mul, map_mul,
      h0, map_zero, zero_mul] at this
    refine mul_ne_zero (pow_ne_zero _ ?_) hD this.symm
    have hk : (A.k : E) ≠ 0 := by exact_mod_cast A.odd.pos.ne'
    push_cast
    exact mul_ne_zero hk (by exact_mod_cast hN)
end GlobalTheory.LatticeIndex
