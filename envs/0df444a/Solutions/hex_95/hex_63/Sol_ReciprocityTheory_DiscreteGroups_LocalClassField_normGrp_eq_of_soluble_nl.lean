-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.normGrp_eq_of_soluble_nl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:35:51.223434+00:00
-- url     : https://prove2.me/submissions/1b48081f-c341-4f64-bc03-a3a687f6baf8

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_07.hex_57.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_PairKEqZeroOfMemNormGrp
import Definitions.hex_37.hex_5e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RestrictedMultiplicativeH1Subsingleton
import Definitions.hex_d6.hex_42.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormLimit
import Theorems.hex_0e.hex_c5.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_maxAb
import Theorems.hex_b4.hex_b1.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_normGrp_le_of_tower_nl
import Theorems.hex_43.hex_82.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_map_resGK_subG_nl
import Theorems.hex_3b.hex_db.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_normGrp_eq_of_cyclic_of_ab
import Theorems.hex_7e.hex_2a.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_cyclic_quotient_nl
import Theorems.hex_a3.hex_9b.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_IsAbLK_normal
import Theorems.hex_5f.hex_c8.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_comap_resGK_subG
import Theorems.hex_34.hex_d5.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_degLK_mul
import Theorems.hex_b5.hex_a7.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_degLK_pos
import Theorems.hex_d6.hex_20.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_subG_eq_of_isOpen
import Theorems.hex_fa.hex_c9.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_finite_GalLK
import Theorems.hex_0e.hex_00.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_isAbLK_self
import Theorems.hex_84.hex_a6.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_isOpen_subG
import Theorems.hex_2f.hex_af.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_range_resGK
import Theorems.hex_fa.hex_41.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_subG_le_iff
import Theorems.hex_7b.hex_db.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_subG_normal_of_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh Function
open scoped commutatorElement
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {p K L}
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution (n : ℕ) : ∀ (K L : IntermediateField ℚ_[p] (PadicAlgCl p))
    (_ : FiniteDimensional ℚ_[p] K) (_ : FiniteDimensional ℚ_[p] L) (_ : K ≤ L) [(subG p K L).Normal]
    (_ : Group.IsSolvable (GalLK p K L)) (E : IntermediateField ℚ_[p] (PadicAlgCl p)) (_ : IsAbLK p K E) (_ : E ≤ L)
    (_ : subG p K E = subG p K L ⊔ commutator (GK p K)), degLK p K L = n → normGrp p K L = normGrp p K E := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro K L hK hL h _ hsol E hE hEL hE' hn
  have : Finite (GalLK p K L) := finite_GalLK hL
  rcases subsingleton_or_nontrivial (GalLK p K L) with hss | hnt
  · have htop : subG p K L = ⊤ := QuotientGroup.subgroup_eq_top_of_subsingleton _ hss
    have hLab : IsAbLK p K L := ⟨h, hL, by rw [htop]; exact le_top⟩
    have : (subG p K K).Normal := (isAbLK_self hK).normal
    have hσ : ∀ g : GalLK p K K, g ∈ Subgroup.zpowers (QuotientGroup.mk (1 : GK p K) : GalLK p K K) := by
      intro g
      induction g using QuotientGroup.induction_on with
      | H g =>
        rw [(QuotientGroup.eq_one_iff g).2 (show g ∈ subG p K K from fun x hx => g.commutes ⟨x, hx⟩)]
        exact Subgroup.one_mem _
    exact normGrp_eq_of_cyclic_of_ab hK (le_refl K) 1 hσ hLab hE hEL hE'
  · obtain ⟨H, s, hHn, hHtop, hs⟩ := exists_cyclic_quotient_nl (G := GalLK p K L)
    obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective s
    let π : GK p K →* GalLK p K L := QuotientGroup.mk' (subG p K L)
    have hπ : Surjective π := QuotientGroup.mk'_surjective _
    have hUle : subG p K L ≤ H.comap π := fun x hx => by
      rw [Subgroup.mem_comap, show π x = 1 from (QuotientGroup.eq_one_iff x).2 hx]
      exact H.one_mem
    obtain ⟨M, hKM, hM, hMU⟩ := exists_subG_eq_of_isOpen hK (H.comap π)
      (Subgroup.isOpen_mono hUle (isOpen_subG hL))
    have hML : M ≤ L := by
      have := (subG_le_iff (L := M) (L' := L) hKM).1 (hMU ▸ hUle)
      rwa [sup_eq_right.2 h] at this
    have hMn : (subG p K M).Normal := hMU ▸ hHn.comap π
    have hσ : ∀ g : GalLK p K M, g ∈ Subgroup.zpowers (QuotientGroup.mk σ : GalLK p K M) := by
      intro g
      induction g using QuotientGroup.induction_on with
      | H g =>
        obtain ⟨k, hk⟩ := hs (π g)
        refine Subgroup.mem_zpowers_iff.2 ⟨k, ?_⟩
        rw [← QuotientGroup.mk_zpow, QuotientGroup.eq, hMU, Subgroup.mem_comap, map_mul, map_inv, map_zpow]
        exact hk
    have hlt : degLK p M L < n := by
      have h1 := degLK_mul hKM hML
      have h2 : degLK p K M ≠ 1 := by
        unfold degLK
        rw [hMU, Subgroup.index_comap_of_surjective _ hπ]
        exact fun h => hHtop (Subgroup.index_eq_one.1 h)
      have h3 := degLK_pos (K := K) hM
      have h4 := degLK_pos (K := M) hL
      rw [← hn, h1]
      exact lt_mul_of_one_lt_left h4 (by omega)
    have hMLn : (subG p M L).Normal := subG_normal_of_le hKM h inferInstance
    have hsolM : Group.IsSolvable (GalLK p M L) := by
      let f : GalLK p M L →* GalLK p K L := QuotientGroup.map _ _ (resGK hKM) (comap_resGK_subG hKM L).ge
      have hf : Injective f := by
        rw [injective_iff_map_eq_one]
        intro x
        induction x using QuotientGroup.induction_on with
        | H z =>
          intro hx
          exact (QuotientGroup.eq_one_iff _).2 ((QuotientGroup.eq_one_iff (resGK hKM z)).1 hx)
      exact Group.isSolvable_of_isSolvable_injective hf
    obtain ⟨E', hE'ab, hE'L, hE'U⟩ := exists_maxAb (K := M) hL hML
    have e1 : normGrp p M L = normGrp p M E' := ih _ hlt M L hM hL hML hsolM E' hE'ab hE'L hE'U rfl
    have hME' := hE'ab.le
    have e2 : normGrp p K L = normGrp p K E' :=
      le_antisymm (normGrp_le_of_tower_nl hL hE'ab.fin hKM hML hME' e1.le)
        (normGrp_le_of_tower_nl hE'ab.fin hL hKM hME' hML e1.ge)
    have e3 : subG p K E' = subG p K L ⊔ ⁅subG p K M, subG p K M⁆ := by
      rw [← map_resGK_subG_nl hKM hME', hE'U, Subgroup.map_sup, map_resGK_subG_nl hKM hML, commutator_def,
        Subgroup.map_commutator, ← MonoidHom.range_eq_map, range_resGK]
    have hE'n : (subG p K E').Normal := by rw [e3]; infer_instance
    have e4 : subG p K E = subG p K E' ⊔ commutator (GK p K) := by
      rw [hE', e3, sup_assoc, commutator_def, sup_eq_right.2 (Subgroup.commutator_mono le_top le_top)]
    have hEE' : E ≤ E' := by
      have := (subG_le_iff (L := E) (L' := E') hE.le).1 (e4 ▸ le_sup_left)
      rwa [sup_eq_right.2 (hKM.trans hME')] at this
    rw [e2]
    exact normGrp_eq_of_cyclic_of_ab hK hKM σ hσ hE'ab hE hEE' e4
end ReciprocityTheory.DiscreteGroups.LocalClassField
