-- Prove2me | solution 1 for Formalism.L2.Col.neighbour_conj_of_topNeighbour
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:48:40.274419+00:00
-- url     : https://prove2.me/submissions/629d92a7-61db-4c50-be31-57d7335ae124

import Definitions.hex_52.hex_a7.Def_Formalism_LocalToGlobal_Columns_CardFilterNeighboursEqPaths
import Definitions.hex_fe.hex_91.Def_Formalism_LocalToGlobal_Columns_NeighbourConjOfTopNeighbour
import Theorems.hex_e4.hex_c6.Thm_Formalism_L2_Col_topNeighbour_inf_eq
import Theorems.hex_ee.hex_26.Thm_Formalism_L2_Col_ideal_smul_topNeighbour_le
import Theorems.hex_c8.hex_5c.Thm_Formalism_L2_Col_dual_ideal_smul_le
import Theorems.hex_7d.hex_d3.Thm_Formalism_L2_Col_conjugatePrime_conjugatePrime
import Theorems.hex_4c.hex_6c.Thm_Formalism_L2_Col_wmp_card_quot
import Theorems.hex_19.hex_e9.Thm_Formalism_L2_Col_wmp_isHeckeNbr_symm
import Theorems.hex_a4.hex_e1.Thm_Formalism_L2_Col_wmp_quot_equiv_of_card


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (Q : HeightOneSpectrum (𝓞 E)) (hne : conjPrime₂ Q ≠ Q) {N Z H : Submodule (𝓞 E) (Sp E n)} {j : ℕ} (hj : j ≤ n)
    (hN : Submodule.IsLattice E N) (hZl : Submodule.IsLattice E Z) (hHl : Submodule.IsLattice E H)
    (huN : IsUnimodular (hStd E n) N) (huZ : IsUnimodular (hStd E n) Z)
    (huH : IsUnimodular (hStd E n) H) (hZ : IsHeckeNbr Q.asIdeal n N Z) (hH : IsHeckeNbr Q.asIdeal j N H) :
    IsHeckeNbr (conjPrime₂ Q).asIdeal (n - j) Z H := by
  have hQZ := ideal_smul_topNeighbour_le Q hne hN huN huZ huH hZ hH
  have hQbH := dual_ideal_smul_le Q huZ huH hQZ
  unfold IsHeckeNbr
  refine ⟨hQbH, ?_, ?_⟩
  · rw [conjIdeal_asIdeal, conjugatePrime_conjugatePrime]
    exact hQZ
  · rw [conjIdeal_asIdeal, conjugatePrime_conjugatePrime]
    have hinf := topNeighbour_inf_eq Q hN hZ
    haveI : Finite (𝓞 E ⧸ Q.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot Q.asIdeal Q.ne_bot
    have hq : 0 < Nat.card (𝓞 E ⧸ Q.asIdeal) := Nat.card_pos
    have hZs := wmp_isHeckeNbr_symm hN hZl huN huZ hZ
    have hHs := wmp_isHeckeNbr_symm hN hHl huN huH hH
    unfold IsHeckeNbr at hZs hHs
    rw [conjIdeal_asIdeal, conjugatePrime_conjugatePrime] at hZs hHs
    obtain ⟨eZ⟩ := hZs.2.2
    obtain ⟨eH⟩ := hHs.2.2
    have cZ : (N ⊓ Z).toAddSubgroup.relIndex Z.toAddSubgroup = Nat.card (𝓞 E ⧸ Q.asIdeal) ^ n := by
      rw [← wmp_card_quot, Nat.card_congr eZ.toEquiv, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin n),
        Fintype.card_fin]
    have cH : (N ⊓ H).toAddSubgroup.relIndex H.toAddSubgroup = Nat.card (𝓞 E ⧸ Q.asIdeal) ^ j := by
      rw [← wmp_card_quot, Nat.card_congr eH.toEquiv, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin j),
        Fintype.card_fin]
    have hQbN_H : (conjPrime₂ Q).asIdeal • N ≤ H := by
      have := hH.2.1
      rwa [conjIdeal_asIdeal] at this
    have hQbN_Z : (conjPrime₂ Q).asIdeal • N ≤ Z := by
      have := hZ.2.1
      rwa [conjIdeal_asIdeal] at this
    have hQbN_N : (conjPrime₂ Q).asIdeal • N ≤ N := Submodule.smul_le_right
    have hint : (Z ⊓ H) ⊓ (N ⊓ H) = (conjPrime₂ Q).asIdeal • N := by
      apply le_antisymm
      · rw [← hinf]
        exact le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left)
      · exact le_inf (le_inf hQbN_Z hQbN_H) (le_inf hQbN_N hQbN_H)
    have hcop : Q.asIdeal ⊔ (conjPrime₂ Q).asIdeal = ⊤ := by
      refine Ideal.IsMaximal.coprime_of_ne Q.isMaximal (conjPrime₂ Q).isMaximal ?_
      intro h
      exact hne (IsDedekindDomain.HeightOneSpectrum.ext h.symm)
    have hsup : (Z ⊓ H) ⊔ (N ⊓ H) = H := by
      refine le_antisymm (sup_le inf_le_right inf_le_right) ?_
      intro x hx
      have h1 : (1 : 𝓞 E) ∈ Q.asIdeal ⊔ (conjPrime₂ Q).asIdeal := by
        rw [hcop]
        exact Submodule.mem_top
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1
      have hx' : x = b • x + a • x := by
        rw [← add_smul, add_comm b a, hab, one_smul]
      rw [hx']
      refine Submodule.add_mem_sup ⟨hQbH (Submodule.smul_mem_smul hb hx), H.smul_mem b hx⟩
        ⟨hH.1 (Submodule.smul_mem_smul ha hx), H.smul_mem a hx⟩
    have c2 := Nat.card_congr (LinearMap.quotientInfEquivSupQuotient (Z ⊓ H) (N ⊓ H)).toEquiv
    rw [← Submodule.comap_inf, wmp_card_quot, wmp_card_quot, hint, hsup] at c2
    have hm := AddSubgroup.relIndex_mul_relIndex ((conjPrime₂ Q).asIdeal • N).toAddSubgroup
      (Z ⊓ H).toAddSubgroup Z.toAddSubgroup ((Submodule.toAddSubgroup_le _ _).mpr (le_inf hQbN_Z hQbN_H))
      ((Submodule.toAddSubgroup_le _ _).mpr inf_le_left)
    rw [c2, cH, ← hinf, inf_comm Z N, cZ] at hm
    have hx : (H ⊓ Z).toAddSubgroup.relIndex Z.toAddSubgroup = Nat.card (𝓞 E ⧸ Q.asIdeal) ^ (n - j) := by
      rw [inf_comm H Z]
      have hpow : Nat.card (𝓞 E ⧸ Q.asIdeal) ^ n =
          Nat.card (𝓞 E ⧸ Q.asIdeal) ^ j * Nat.card (𝓞 E ⧸ Q.asIdeal) ^ (n - j) := by
        rw [← pow_add, Nat.add_sub_cancel' hj]
      rw [hpow] at hm
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hq j) hm
    refine wmp_quot_equiv_of_card Q _ ?_ ?_
    · intro p hp x
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact ⟨hQZ (Submodule.smul_mem_smul hp z.2), (p • z).2⟩
    · rw [wmp_card_quot, hx]
end Formalism.L2.Col
