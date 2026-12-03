-- Prove2me | solution 1 for GroundTheory.ProfCoh.exists_sum_mul_div_localDegree_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T08:33:27.87795+00:00
-- url     : https://prove2.me/submissions/0e097415-7d3b-4948-a8ed-630e8082220d

import Mathlib
import Theorems.hex_c1.hex_59.Thm_P2M_GroundTheory_Global_firstInequality__66e81aacc9f0
import Definitions.hex_f1.hex_45.Def_GroundTheory_GlobalFields_SplittingFromInequality_Decomposition
import Definitions.hex_5a.hex_21.Def_GroundTheory_GlobalFields_FirstInequality
import Definitions.hex_1d.hex_d4.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Finite
import Definitions.hex_f0.hex_0b.Def_GroundTheory_GlobalFields_IdeleClassGroup_InvariantsGalois
import Definitions.hex_16.hex_90.Def_GroundTheory_GlobalFields_Adele_BaseChange_FiniteMap
import Definitions.hex_41.hex_54.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalDegreeGen
import Theorems.hex_c6.hex_5e.Thm_GroundTheory_ProfCoh_card_stabilizer_eq_localDegree
import Theorems.hex_41.hex_9a.Thm_GroundTheory_ProfCoh_nonempty_heightOneSpectrum
import Theorems.hex_f0.hex_d0.Thm_GroundTheory_Global_AdeleBaseChange_finiteAdeleMap_apply
import Theorems.hex_0e.hex_83.Thm_GroundTheory_Global_AdeleBaseChange_finiteTensorHomeomorph_apply
import Theorems.hex_7f.hex_23.Thm_GroundTheory_Global_FirstInequality_closure_stabilizer_eq_top
import Theorems.hex_e4.hex_07.Thm_GroundTheory_Global_IdeleClassLimit_coe_coe_kerEquiv
import Theorems.hex_0a.hex_75.Thm_GroundTheory_Global_IdeleClassLimit_lift_of
import Theorems.hex_13.hex_e3.Thm_GroundTheory_Global_IdeleClassLimit_of_ideleClassMap
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_7b.hex_4e.Thm_GroundTheory_Global_IdeleGroup_coe_smul_sIdeles
import Theorems.hex_c7.hex_30.Thm_GroundTheory_Global_IdeleGroup_coe_standardOpenSubgroupEquiv_symm_apply
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_f4.hex_50.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_fst
import Theorems.hex_00.hex_61.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_snd
import Theorems.hex_cb.hex_5c.Thm_GroundTheory_Global_InfinitePlace_infiniteAdeleRingMap_apply
import Theorems.hex_de.hex_95.Thm_GroundTheory_Global_InfinitePlace_piPlacesOverEquiv_apply
import Theorems.hex_3f.hex_a2.Thm_GroundTheory_Global_InfinitePlace_tensorInfiniteAdeleRingHomeomorph_apply
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_c6.hex_ff.Thm_GroundTheory_Global_SemiLocal_tensorHomeomorph_apply
import Theorems.hex_18.hex_8f.Thm_GroundTheory_Global_coe_decomposition_smul_integerUnits
import Theorems.hex_f5.hex_64.Thm_GroundTheory_Global_coe_decomposition_smul_integers
import Theorems.hex_28.hex_70.Thm_GroundTheory_Global_coe_decomposition_smul_units
import Theorems.hex_36.hex_50.Thm_GroundTheory_Global_coe_integerUnitsAddEquiv
import Theorems.hex_bc.hex_8f.Thm_GroundTheory_Global_coeff_permOfFun
import Theorems.hex_10.hex_a7.Thm_GroundTheory_Global_cycSub_apply
import Theorems.hex_b1.hex_46.Thm_GroundTheory_Global_decompositionMulEquiv_apply
import Theorems.hex_d9.hex_97.Thm_GroundTheory_Global_ideleClassEquiv_ideleClassMap
import Theorems.hex_91.hex_d9.Thm_GroundTheory_Global_ideleClassEquiv_mk
import Theorems.hex_f8.hex_99.Thm_GroundTheory_Global_ideleClassEquiv_refl
import Theorems.hex_22.hex_ce.Thm_GroundTheory_Global_ideleClassMap_mk
import Theorems.hex_2c.hex_7d.Thm_GroundTheory_Global_ideleClassNorm_ideleClassEquiv
import Theorems.hex_35.hex_84.Thm_GroundTheory_Global_ideleClassNorm_mk
import Theorems.hex_8b.hex_8c.Thm_GroundTheory_Global_ideleClassNorm_smul
import Theorems.hex_5b.hex_a7.Thm_GroundTheory_Global_ideleEquiv_ideleEmbedding
import Theorems.hex_50.hex_db.Thm_GroundTheory_Global_ideleNorm_ideleEquiv
import Theorems.hex_7b.hex_b5.Thm_GroundTheory_Global_infiniteDecompositionMulEquiv_apply
import Theorems.hex_2b.hex_db.Thm_GroundTheory_Global_normHom_apply
import Theorems.hex_49.hex_7e.Thm_GroundTheory_Global_piRep_apply
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_43.hex_6f.Thm_GroundTheory_Global_smul_ideleClassMap
import Theorems.hex_f3.hex_0b.Thm_GroundTheory_Global_smul_mk
import Theorems.hex_fa.hex_dc.Thm_GroundTheory_GroupCoh_restrictEnd_apply
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_83.hex_b3.Thm_GroundTheory_LocalField_StableFiltration_coe_smul_F
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_09.hex_a4.Thm_GroundTheory_LocalField_coe_smul_integerUnits
import Theorems.hex_21.hex_09.Thm_GroundTheory_LocalField_galoisEquivResidue_apply
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_7f.hex_57.Thm_GroundTheory_ProfCoh_coe_galRootsOfUnityHom_apply
import Theorems.hex_37.hex_e8.Thm_P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7
import Theorems.hex_f9.hex_f8.Thm_P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
import Theorems.hex_93.hex_83.Thm_P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
import Theorems.hex_fb.hex_d7.Thm_P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
import Theorems.hex_e6.hex_45.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
import Theorems.hex_83.hex_bc.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
import Theorems.hex_43.hex_90.Thm_P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
import Theorems.hex_4a.hex_bf.Thm_P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.AdeleBaseChange.finiteAdeleMap_apply
attribute [local simp] GroundTheory.Global.AdeleBaseChange.finiteTensorHomeomorph_apply
attribute [local simp] GroundTheory.Global.IdeleClassLimit.coe_coe_kerEquiv
attribute [local simp] GroundTheory.Global.IdeleClassLimit.lift_of
attribute [local simp] GroundTheory.Global.IdeleClassLimit.of_ideleClassMap
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_smul_sIdeles
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_standardOpenSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_snd
attribute [local simp] GroundTheory.Global.InfinitePlace.infiniteAdeleRingMap_apply
attribute [local simp] GroundTheory.Global.InfinitePlace.piPlacesOverEquiv_apply
attribute [local simp] GroundTheory.Global.InfinitePlace.tensorInfiniteAdeleRingHomeomorph_apply
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.SemiLocal.tensorHomeomorph_apply
attribute [local simp] GroundTheory.Global.coe_decomposition_smul_integerUnits
attribute [local simp] GroundTheory.Global.coe_decomposition_smul_integers
attribute [local simp] GroundTheory.Global.coe_decomposition_smul_units
attribute [local simp] GroundTheory.Global.coe_integerUnitsAddEquiv
attribute [local simp] GroundTheory.Global.coeff_permOfFun
attribute [local simp] GroundTheory.Global.cycSub_apply
attribute [local simp] GroundTheory.Global.decompositionMulEquiv_apply
attribute [local simp] GroundTheory.Global.ideleClassEquiv_ideleClassMap
attribute [local simp] GroundTheory.Global.ideleClassEquiv_mk
attribute [local simp] GroundTheory.Global.ideleClassEquiv_refl
attribute [local simp] GroundTheory.Global.ideleClassMap_mk
attribute [local simp] GroundTheory.Global.ideleClassNorm_ideleClassEquiv
attribute [local simp] GroundTheory.Global.ideleClassNorm_mk
attribute [local simp] GroundTheory.Global.ideleClassNorm_smul
attribute [local simp] GroundTheory.Global.ideleEquiv_ideleEmbedding
attribute [local simp] GroundTheory.Global.ideleNorm_ideleEquiv
attribute [local simp] GroundTheory.Global.infiniteDecompositionMulEquiv_apply
attribute [local simp] GroundTheory.Global.normHom_apply
attribute [local simp] GroundTheory.Global.piRep_apply
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] GroundTheory.Global.smul_ideleClassMap
attribute [local simp] GroundTheory.Global.smul_mk
attribute [local simp] GroundTheory.GroupCoh.restrictEnd_apply
attribute [local simp] GroundTheory.LocalField.StableFiltration.coe_smul_F
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.coe_smul_integerUnits
attribute [local simp] GroundTheory.LocalField.galoisEquivResidue_apply
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] GroundTheory.ProfCoh.coe_galRootsOfUnityHom_apply
attribute [local simp] P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
attribute [local simp] P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open NumberField IntermediateField GroundTheory.Global FiniteSubfield IsDedekindDomain Module
open scoped GroundTheory.Global.SemiLocal Pointwise
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable {K E : FiniteSubfield} [Fact (K ≤ E)] [IsGalois K.1 E.1]
variable (E)
namespace GroundTheory.ProfCoh
theorem _root_.solution [IsCyclic Gal(E.1/K.1)] :
    ∃ (s : Finset (HeightOneSpectrum (𝓞 K.1))) (c : HeightOneSpectrum (𝓞 K.1) → ℤ),
      (∀ v ∈ s, localDegree E v ∣ finrank K.1 E.1) ∧
        ∑ v ∈ s, c v * ((finrank K.1 E.1 / localDegree E v : ℕ) : ℤ) = 1 := by
  classical
  set n := finrank K.1 E.1 with hn
  have hcard : Nat.card Gal(E.1/K.1) = n := IsGalois.card_aut_eq_finrank K.1 E.1
  have hn0 : n ≠ 0 := Module.finrank_pos.ne'
  let dl : HeightOneSpectrum (𝓞 E.1) → ℕ := fun w => localDegree E (AdeleBaseChange.below K.1 w)
  have hdl : ∀ w, Nat.card (MulAction.stabilizer Gal(E.1/K.1) w.asIdeal) = dl w := fun w =>
    card_stabilizer_eq_localDegree (AdeleBaseChange.below K.1 w) ⟨w, AdeleBaseChange.liesOver_below w⟩
  have hdvd : ∀ w, dl w ∣ n := fun w => by
    rw [← hdl w, ← hcard]
    exact Subgroup.card_subgroup_dvd_card _
  have hdlpos : ∀ w, 0 < dl w := fun w => Nat.pos_of_ne_zero fun h => by
    have := hdvd w
    rw [h, zero_dvd_iff] at this
    exact hn0 this
  let A : Finset ℕ := n.divisors.filter fun a => ∃ w : HeightOneSpectrum (𝓞 E.1), n / dl w = a
  have hA : ∀ w, n / dl w ∈ A := fun w =>
    Finset.mem_filter.2 ⟨Nat.mem_divisors.2 ⟨Nat.div_dvd_of_dvd (hdvd w), hn0⟩, w, rfl⟩
  choose pick hpick using fun a (ha : a ∈ A) => (Finset.mem_filter.1 ha).2
  obtain ⟨w₀⟩ := nonempty_heightOneSpectrum E.1
  have hdivpos : ∀ w, 0 < n / dl w := fun w =>
    Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (hdvd w)) (hdlpos w)

  have hg : A.gcd id = 1 := by
    set g := A.gcd id with hgdef
    have hg0 : g ≠ 0 := by
      intro h0
      have := Finset.gcd_dvd (f := id) (hA w₀)
      rw [← hgdef, h0, zero_dvd_iff] at this
      exact (hdivpos w₀).ne' this
    let := IsCyclic.commGroup (α := Gal(E.1/K.1))
    let H : Subgroup Gal(E.1/K.1) := (powMonoidHom (n / g) : Gal(E.1/K.1) →* Gal(E.1/K.1)).ker
    have hle : ∀ w : HeightOneSpectrum (𝓞 E.1), MulAction.stabilizer Gal(E.1/K.1) w.asIdeal ≤ H := by
      intro w x hx
      obtain ⟨k, hk⟩ : g ∣ n / dl w := Finset.gcd_dvd (f := id) (hA w)
      have hdw : dl w ∣ n / g := by
        refine ⟨k, ?_⟩
        have h1 : n = dl w * (g * k) := by rw [← hk, Nat.mul_div_cancel' (hdvd w)]
        rw [h1, mul_comm g k, ← mul_assoc, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hg0)]
      obtain ⟨j, hj⟩ := hdw
      change x ^ (n / g) = 1
      have hx1 : x ^ dl w = 1 := by
        rw [← hdl w]
        exact congrArg Subtype.val
          (pow_card_eq_one' (G := MulAction.stabilizer Gal(E.1/K.1) w.asIdeal) (x := ⟨x, hx⟩))
      rw [hj, pow_mul, hx1, one_pow]
    have htop := FirstInequality.closure_stabilizer_eq_top (K := K.1) (L := E.1) _root_.P2M_GroundTheory_Global_firstInequality__66e81aacc9f0
      (T := ∅) Set.finite_empty
    have hH : (⊤ : Subgroup Gal(E.1/K.1)) ≤ H := by
      rw [← htop, Subgroup.closure_le]
      intro x hx
      obtain ⟨w, _, hxw⟩ := Set.mem_iUnion₂.1 hx
      exact hle w hxw
    obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := Gal(E.1/K.1))
    have hord : orderOf γ = n := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hγ, hcard]
    have hγH : γ ^ (n / g) = 1 := hH (Subgroup.mem_top γ)
    have hdvd' : n ∣ n / g := by
      have := orderOf_dvd_of_pow_eq_one hγH
      rwa [hord] at this
    have hpos : 0 < n / g := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0)
      ((Finset.gcd_dvd (f := id) (hA w₀)).trans (Nat.div_dvd_of_dvd (hdvd w₀)))) (Nat.pos_of_ne_zero hg0)
    have hle' : n ≤ n / g := Nat.le_of_dvd hpos hdvd'
    by_contra hgt
    have hgt' : 1 < g := by omega
    have := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) hgt'
    omega

  obtain ⟨c, hc⟩ := Finset.gcd_eq_sum_mul A (fun a => (a : ℤ))
  have hgZ : A.gcd (fun a => (a : ℤ)) = 1 := by
    have h1 : (A.gcd fun a => (a : ℤ)).natAbs ∣ A.gcd id :=
      Finset.dvd_gcd fun a ha => by
        have := Int.natAbs_dvd_natAbs.2 (Finset.gcd_dvd (s := A) (f := fun a : ℕ => (a : ℤ)) ha)
        simpa using this
    rw [hg, Nat.dvd_one] at h1
    have h2 : 0 ≤ A.gcd fun a => (a : ℤ) :=
      Int.nonneg_of_normalize_eq_self (Finset.normalize_gcd (s := A) (f := fun a => (a : ℤ)))
    rw [← Int.natAbs_of_nonneg h2, h1, Nat.cast_one]
  let f : {a // a ∈ A} → HeightOneSpectrum (𝓞 K.1) := fun a => AdeleBaseChange.below K.1 (pick a.1 a.2)
  have hf : ∀ a : {a // a ∈ A}, n / localDegree E (f a) = a.1 := fun a => hpick a.1 a.2
  have hfinj : Set.InjOn f (A.attach : Set {a // a ∈ A}) := fun a _ b _ hab => by
    apply Subtype.ext
    rw [← hf a, ← hf b, hab]
  refine ⟨A.attach.image f, fun v => c (n / localDegree E v), fun v hv => ?_, ?_⟩
  · obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hv
    exact hdvd (pick a.1 a.2)
  · rw [Finset.sum_image hfinj]
    simp_rw [hf]
    rw [Finset.sum_attach A (fun a => c a * (a : ℤ)), ← hgZ, hc]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
end GroundTheory.ProfCoh
