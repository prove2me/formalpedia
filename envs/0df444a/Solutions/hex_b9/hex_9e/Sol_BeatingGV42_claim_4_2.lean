-- Prove2me | solution 1 for BeatingGV42.claim_4_2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T12:15:11.890515+00:00
-- url     : https://prove2.me/submissions/70de6358-8d63-4ef7-a11e-960e7815b4ba

import Mathlib
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_d5.hex_fc.Def_AlgebraicCurve_PlaceEvaluation
import Definitions.hex_92.hex_cf.Def_BeatingGV42_goppaCode
import Definitions.hex_42.hex_99.Def_BeatingGV42_degClasses
import Definitions.hex_ea.hex_8b.Def_BeatingGV42_divOf
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_c6.hex_65.Def_AlgebraicCurve_Repartitions
import Theorems.hex_1a.hex_0d.Thm_AlgebraicCurve_Place_exists_forall_adicValuation_sub_eq

section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

open AlgebraicCurve

namespace BeatingGV42.Dev.A

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

lemma divOf_apply [HasPrincipalDivisors k F] {f : F} (hf : f ≠ 0) (v : Place k F) :
    divOf (k := k) f v = v.ord f := by
  unfold divOf
  rw [dif_neg hf]
  exact (Classical.choose_spec (HasPrincipalDivisors.exists_divisor (K := k) f hf)).1 v

lemma divOf_principal [HasPrincipalDivisors k F] {f : F} (hf : f ≠ 0) :
    divOf (k := k) f ∈ Divisor.principal (K := k) (F := F) :=
  ⟨f, hf, fun v => divOf_apply hf v⟩

end BeatingGV42.Dev.A
end

section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

open AlgebraicCurve

namespace BeatingGV42

theorem chk_claim_4_2 (k F : Type*) [Field k] [Finite k] [Field F] [Algebra k F]
    [IsCurveOver k F] [Algebra.EssFiniteType k F] (hC : ConstantsAreBase k F)
    {N : ℕ} (P : Fin N → Place k F) (hP : Function.Injective P) (hdeg : ∀ i, (P i).deg = 1)
    (m : ℕ) (hm : 2 * (genusFF k F : ℤ) - 2 < m) (hmN : m < N) :
    ∀ γ ∈ degClasses k F m, ∃ G : Divisor k F,
      (QuotientAddGroup.mk G : Pic k F) = γ ∧ ∀ i, G (P i) = 0 := by
  classical
  intro γ hγ
  obtain ⟨G0, _, hG0γ⟩ := hγ
  have hN : 0 < N := by omega
  obtain ⟨f, hf⟩ := Place.exists_forall_adicValuation_sub_eq
    (K := k) (F := F) (Finset.univ.image P) (fun _ => 0) (fun v => G0 v)
  have hv : ∀ i, (P i).adicValuation f = WithZero.exp (G0 (P i)) := fun i => by
    have := hf (P i) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    simpa using this
  have hf0 : f ≠ 0 := by
    intro h
    have := hv ⟨0, hN⟩
    rw [h, map_zero] at this
    exact WithZero.exp_ne_zero this.symm
  refine ⟨G0 + BeatingGV42.divOf f, ?_, fun i => ?_⟩
  · have hz : (QuotientAddGroup.mk (BeatingGV42.divOf (k := k) f) : Pic k F) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr (BeatingGV42.Dev.A.divOf_principal hf0)
    rw [QuotientAddGroup.mk_add, hz, add_zero, hG0γ]
  · rw [Finsupp.add_apply, BeatingGV42.Dev.A.divOf_apply hf0]
    have : (P i).ord f = -G0 (P i) := by
      unfold Place.ord
      rw [hv i, WithZero.log_exp]
    rw [this, add_neg_cancel]

end BeatingGV42
end

theorem solution : type_of% @BeatingGV42.chk_claim_4_2 := @BeatingGV42.chk_claim_4_2
