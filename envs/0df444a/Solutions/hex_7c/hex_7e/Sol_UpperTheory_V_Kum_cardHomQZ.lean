-- Prove2me | solution 1 for UpperTheory.V.Kum.cardHomQZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:35:55.297924+00:00
-- url     : https://prove2.me/submissions/a30cef0d-79fb-44b2-a156-524b41fbcf57

import Definitions.hex_8b.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_Mk0IdMapCongr
import Definitions.hex_26.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ZmodToQZ
import Definitions.hex_6a.hex_b1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_CardHomQZ
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_d0.hex_e7.Thm_UpperTheory_V_Kum_zmodToQZ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv


section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum
private theorem cardTors (l : ℕ) [Fact l.Prime] (n : ℕ) (hn : n ≠ 0) :
    Nat.card {x : QZ l // (n : ℤ) • x = 0} = l ^ n.factorization l := by
  have hl : l.Prime := Fact.out
  obtain ⟨ι, hι, hr, -⟩ := zmodToQZ l (n.factorization l)
  have hcop : ¬ l ∣ n / l ^ n.factorization l := Nat.not_dvd_ordCompl hl hn
  have hu : IsUnit ((n / l ^ n.factorization l : ℕ) : ℤ_[l]) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
    exact (Nat.Prime.coprime_iff_not_dvd hl).2 hcop
  have key : ∀ x : QZ l, (n : ℤ) • x = 0 ↔ x ∈ Set.range ι := by
    intro x
    rw [hr, natCast_zsmul, ← Nat.cast_smul_eq_nsmul ℤ_[l]]
    conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n l, mul_comm, Nat.cast_mul, mul_smul]
    rw [hu.smul_eq_zero, Nat.cast_pow]
  rw [Nat.card_congr (Equiv.subtypeEquivRight key)]
  exact (Nat.card_range_of_injective hι).trans (Nat.card_zmod _)
private theorem cardZmod (l : ℕ) [Fact l.Prime] (n : ℕ) (hn : n ≠ 0) :
    Nat.card (ZMod n →+ QZ l) = l ^ n.factorization l := by
  rw [← cardTors l n hn, ← Nat.card_congr (ZMod.lift n)]
  exact (Nat.card_congr ((zmultiplesHom (QZ l)).subtypeEquiv fun x => by simp)).symm
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum
namespace UpperTheory.V.Kum
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime] (A : Type) [AddCommGroup A] [Finite A], Nat.card (A →+ QZ l) = l ^ (Nat.card A).factorization l := by
  intro l _ A _ _
  classical
  obtain ⟨ι, _, n, hn, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' A
  have hn0 : ∀ i, n i ≠ 0 := fun i => by have := hn i; omega
  have h1 : Nat.card A = ∏ i, n i := by
    rw [Nat.card_congr (e.toEquiv.trans DFinsupp.equivFunOnFintype), Nat.card_pi]
    simp
  have e2 : (A →+ QZ l) ≃ (∀ i, ZMod (n i) →+ QZ l) :=
    (AddEquiv.addMonoidHomCongrLeftEquiv e).trans (DFinsupp.liftAddHom).toEquiv.symm
  rw [Nat.card_congr e2, Nat.card_pi, h1, Nat.factorization_prod fun i _ => hn0 i, Finsupp.finset_sum_apply,
    ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun i _ => cardZmod l _ (hn0 i)
end UpperTheory.V.Kum
