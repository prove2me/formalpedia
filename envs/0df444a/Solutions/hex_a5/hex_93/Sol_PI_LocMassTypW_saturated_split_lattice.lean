-- Prove2me | solution 1 for PI.LocMassTypW.saturated_split_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:30:55.425207+00:00
-- url     : https://prove2.me/submissions/a6d136d8-3e5f-42ec-9900-2bbe0ac9f3b0

import Definitions.hex_a9.hex_41.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_SatSplit
import Definitions.hex_5f.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_SaturatedSplitLattice
import Theorems.hex_fe.hex_1d.Thm_PI_LocMassTypW_WSatP_leftInv_field
import Theorems.hex_85.hex_ca.Thm_PI_LocMassTypW_WSatP_leftInv_lift
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypW
open Matrix IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
namespace PI.LocMassTypW
theorem _root_.solution : SatSplit := by
  intro F _ _ v n m A hsat
  apply WSatP.leftInv_lift
  apply WSatP.leftInv_field
  intro tb htb
  by_contra hne
  obtain ⟨j, hj⟩ : ∃ j, tb j ≠ 0 := by
    by_contra hall
    exact hne (funext fun k => not_not.mp fun h' => hall ⟨k, h'⟩)
  let t : Fin m → v.adicCompletionIntegers F := fun j =>
    Classical.choose (IsLocalRing.residue_surjective (tb j))
  have ht : ∀ j, IsLocalRing.residue _ (t j) = tb j := fun j =>
    Classical.choose_spec (IsLocalRing.residue_surjective (tb j))
  have htj : IsUnit (t j) :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).mp (by rw [ht]; exact hj)
  have hAt : ∀ i, (A *ᵥ t) i ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) := by
    intro i
    rw [← IsLocalRing.residue_eq_zero_iff, RingHom.map_mulVec]
    have : (IsLocalRing.residue _ ∘ t) = tb := funext ht
    rw [this, htb]
    rfl
  obtain ⟨x, hx⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers F)
  let I : Ideal (v.adicCompletionIntegers F) := Ideal.span (insert x (Set.range (A *ᵥ t)))
  obtain ⟨c, hc⟩ := (IsPrincipalIdealRing.principal I).principal
  have hmemI : ∀ y ∈ insert x (Set.range (A *ᵥ t)), ∃ q, q * c = y := by
    intro y hy
    have : y ∈ I := Ideal.subset_span hy
    rw [hc] at this
    exact Ideal.mem_span_singleton'.mp this
  have hcm : c ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) := by
    have : c ∈ I := by rw [hc]; exact Submodule.mem_span_singleton_self c
    refine (Ideal.span_le.mpr ?_) this
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact (IsLocalRing.mem_maximalIdeal _).mpr hx.not_isUnit
    · exact hAt i
  have hc0 : c ≠ 0 := by
    rintro rfl
    obtain ⟨q, hq⟩ := hmemI x (Set.mem_insert _ _)
    rw [mul_zero] at hq
    exact hx.ne_zero hq.symm
  have hcK : (c : v.adicCompletion F) ≠ 0 := by
    intro h0; exact hc0 (Subtype.ext h0)
  let f := (v.adicCompletionIntegers F).subtype
  let t' : Fin m → v.adicCompletion F := (c : v.adicCompletion F)⁻¹ • (f ∘ t)
  have hint : ∀ i, (A.map (fun a => (a : v.adicCompletion F)) *ᵥ t') i ∈
      v.adicCompletionIntegers F := by
    intro i
    obtain ⟨q, hq⟩ := hmemI ((A *ᵥ t) i) (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
    have e1 : (A.map (fun a => (a : v.adicCompletion F)) *ᵥ t') i =
        (c : v.adicCompletion F)⁻¹ * f ((A *ᵥ t) i) := by
      rw [Matrix.mulVec_smul, RingHom.map_mulVec]
      rfl
    rw [e1, ← hq, map_mul]
    have e2 : (c : v.adicCompletion F)⁻¹ * (f q * f c) = f q := by
      change (c : v.adicCompletion F)⁻¹ * (f q * (c : v.adicCompletion F)) = f q
      field_simp
    rw [e2]
    exact q.2
  have hj' := hsat t' hint j
  have e3 : t' j = (c : v.adicCompletion F)⁻¹ * (t j : v.adicCompletion F) := rfl
  rw [e3] at hj'
  set s : v.adicCompletionIntegers F := ⟨_, hj'⟩ with hs
  have hts : t j = c * s := by
    apply Subtype.ext
    change (t j : v.adicCompletion F) = (c : v.adicCompletion F) * ((c : v.adicCompletion F)⁻¹ * (t j : v.adicCompletion F))
    field_simp
  have : t j ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) := by
    rw [hts]; exact Ideal.mul_mem_right _ _ hcm
  exact ((IsLocalRing.mem_maximalIdeal _).mp this) htj
end PI.LocMassTypW
