-- Prove2me | solution 1 for Formalism.MainNotions.OrbitPlaces.classSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:05:02.904912+00:00
-- url     : https://prove2.me/submissions/bc2fcaf0-105e-40cc-bc69-5ce9d641c14d

import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_f2.hex_96.Def_Development_AutomorphicArithmetic_OrbitLabellings_ColDefs
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Theorems.hex_6c.hex_61.Thm_Formalism_MainNotions_OrbitPlaces_val_nat_nonneg
import Theorems.hex_c3.hex_58.Thm_Formalism_MainNotions_OrbitPlaces_val_coprime
import Theorems.hex_87.hex_0e.Thm_Formalism_MainNotions_OrbitPlaces_vAdd_mul
import Theorems.hex_ec.hex_bb.Thm_Formalism_MainNotions_OrbitPlaces_p_ne
import Theorems.hex_4e.hex_c2.Thm_Formalism_MainNotions_OrbitPlaces_vAdd_pow
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
open scoped BigOperators
open Classical
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.WeilJacquetShalikaLaw
open Formalism Formalism.MainNotions Formalism.MainNotions.OrbitPlaces
variable {D : D7}
variable {L : SizeData₂ D}
variable {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P} {w : D.what₂.places.Pl}
namespace Formalism.MainNotions.OrbitPlaces
theorem _root_.solution (V : ValLat M w) {i : ℕ} (hi : i < D.R.m) {s : ℝ} {n : ℕ} (hn : n ≠ 0)
    (hdiv : ∀ c, Nat.card (C.stab i c) ∣ n) (hF : ∀ φ ∈ M.Fi i, C.K i φ ∈ M.Fi (i + 1)) (hP : PairGe V i s) :
    KG M w i (s - (padicValNat (D.what₂.places.resChar w) n : ℝ)) := by
  intro x hx
  obtain ⟨a, ha, hpair⟩ := hP
  have hφ := (V.lat_iff i hi.le (M.emb i x)).1 ⟨x, Submodule.subset_span hx, rfl⟩
  by_cases ha0 : a = 0
  · refine ⟨0, ?_, 0, 0, Submodule.zero_mem _, by simp, Or.inl rfl⟩
    rw [map_zero]
    funext c'
    show (0 : C.Y (i + 1) → ℂ) = ∑ c, C.wt i c • C.Kmap i c c' (M.emb i x c)
    symm
    refine Finset.sum_eq_zero fun c _ => ?_
    obtain ⟨g, _, hg⟩ := hpair c c' _ (hφ.2 c)
    rw [hg, ha0, map_zero, zero_smul, smul_zero]
  · choose g hgmem hg using fun c c' => hpair c c' _ (hφ.2 c)
    have hpp := D.what₂.places.resChar_prime w
    obtain ⟨k, hk⟩ : ∃ k, k = padicValNat (D.what₂.places.resChar w) n := ⟨_, rfl⟩
    obtain ⟨n', hn'⟩ : ∃ n', n' = n / D.what₂.places.resChar w ^ n.factorization (D.what₂.places.resChar w) := ⟨_, rfl⟩
    have hfac : n.factorization (D.what₂.places.resChar w) = k := by rw [hk, Nat.factorization_def n hpp]
    have hprod : D.what₂.places.resChar w ^ k * n' = n := by
      rw [hn', ← hfac]; exact Nat.ordProj_mul_ordCompl_eq_self n _
    have hcop : Nat.Coprime n' (D.what₂.places.resChar w) := by
      rw [hn']; exact (Nat.coprime_ordCompl hpp hn).symm
    have hn'0 : n' ≠ 0 := by rintro rfl; simp at hprod; exact hn hprod.symm
    have hcard : ∀ c, Nat.card (C.stab i c) ≠ 0 := fun c => Nat.card_pos.ne'
    have hq : ∀ c, n / Nat.card (C.stab i c) * Nat.card (C.stab i c) = D.what₂.places.resChar w ^ k * n' := fun c => by
      rw [hprod]; exact Nat.div_mul_cancel (hdiv c)
    have hq0 : ∀ c, n / Nat.card (C.stab i c) ≠ 0 := fun c h0 => by
      have := hq c; rw [h0, zero_mul, hprod] at this; exact hn this.symm
    let r : C.cls i → D.what₂.LL := fun c => ((n / Nat.card (C.stab i c) : ℕ) : D.what₂.LL) * ((n' : ℕ) : D.what₂.LL)⁻¹
    have hr : ∀ c, r c ∈ intW D.what₂.places w := fun c => by
      show (0 : WithTop ℤ) ≤ D.what₂.places.val w (r c)
      rw [AddValuation.map_mul, AddValuation.map_inv, val_coprime w n' hcop, neg_zero, add_zero]
      exact val_nat_nonneg w _
    let pk : D.what₂.LL := ((D.what₂.places.resChar w : ℕ) : D.what₂.LL) ^ k
    have hpk : pk ≠ 0 := pow_ne_zero _ (p_ne w)
    have hwt : ∀ c, C.wt i c = D.what₂.embLL (pk⁻¹ * r c) := fun c => by
      have e1 : ((n / Nat.card (C.stab i c) : ℕ) : ℂ) * ((Nat.card (C.stab i c) : ℕ) : ℂ) =
          ((D.what₂.places.resChar w : ℕ) : ℂ) ^ k * ((n' : ℕ) : ℂ) := by exact_mod_cast hq c
      have c1 : ((Nat.card (C.stab i c) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (hcard c)
      have c2 : ((n / Nat.card (C.stab i c) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (hq0 c)
      have c3 : ((D.what₂.places.resChar w : ℕ) : ℂ) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hpp.ne_zero)
      have c4 : ((n' : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn'0
      show (((Nat.card (C.stab i c) : ℕ) : ℂ))⁻¹ = _
      simp only [pk, r, map_mul, map_inv₀, map_pow, map_natCast]
      field_simp
      linear_combination (-1 : ℂ) * e1
    let b : D.what₂.LL := a * pk⁻¹
    have hb0 : b ≠ 0 := mul_ne_zero ha0 (inv_ne_zero hpk)
    let ψ : C.cls (i + 1) → C.Y (i + 1) → ℂ := fun c' => ∑ c, D.what₂.embLL (r c) • g c c'
    have hK : C.K i (M.emb i x) = D.what₂.embLL b • ψ := by
      funext c'
      show ∑ c, C.wt i c • C.Kmap i c c' (M.emb i x c) = D.what₂.embLL b • ∑ c, D.what₂.embLL (r c) • g c c'
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hg c c', hwt c, smul_smul, smul_smul, ← map_mul, ← map_mul]
      congr 2
      simp only [b]; ring
    have hbC : D.what₂.embLL b ≠ 0 := (map_ne_zero D.what₂.embLL).2 hb0
    have hψF : ψ ∈ M.Fi (i + 1) := by
      have : ψ = (D.what₂.embLL b)⁻¹ • C.K i (M.emb i x) := by rw [hK, smul_smul, inv_mul_cancel₀ hbC, one_smul]
      rw [this]
      exact Submodule.smul_mem _ _ (hF _ hφ.1)
    obtain ⟨z, hz, hzψ⟩ := (V.lat_iff (i + 1) hi ψ).2
      ⟨hψF, fun c' => AddSubgroup.sum_mem _ fun c _ => V.val_smul _ _ _ (hr c) _ (hgmem c c')⟩
    refine ⟨b • z, ?_, b, z, hz, rfl, Or.inr ?_⟩
    · rw [LinearMap.map_smulₛₗ, hzψ, hK]
    · have h1 := ha.resolve_left ha0
      have h2 : vAdd (D.plEq w) a = vAdd (D.plEq w) b + (k : ℤ) * (D.what₂.places.ramIdx w : ℤ) := by
        rw [← vAdd_pow w k, ← vAdd_mul w hb0 hpk]
        congr 1
        simp only [b]; rw [mul_assoc, inv_mul_cancel₀ hpk, mul_one]
      rw [← hk]
      have h3 : (vAdd (D.plEq w) a : ℝ) = (vAdd (D.plEq w) b : ℝ) + (k : ℝ) * (D.what₂.places.ramIdx w : ℝ) := by
        exact_mod_cast h2
      unfold ur at h1 ⊢
      nlinarith [h1, h3]
end Formalism.MainNotions.OrbitPlaces
