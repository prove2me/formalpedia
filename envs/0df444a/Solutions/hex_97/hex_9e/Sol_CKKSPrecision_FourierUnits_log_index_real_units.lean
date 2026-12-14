-- Prove2me | solution 1 for CKKSPrecision.FourierUnits.log_index_real_units
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T09:17:15.254829+00:00
-- url     : https://prove2.me/submissions/0cb6a019-48c1-4fb1-8922-0367277ac65b

import Mathlib
import Definitions.hex_fb.hex_c9.Def_CKKSPrecision_FourierUnits_arithmetic_model

open CKKSPrecision.FourierUnits NumberField
open scoped NumberField

private theorem torsion_mem_generators (m : ℕ+) (u : (K m)ˣ) (hu : IsOfFinOrder (u : K m)) :
    u ∈ Subgroup.closure (circularGenerators m) := by
  let G := Subgroup.closure (circularGenerators m)
  have hz : IsPrimitiveRoot (zeta m) (m : ℕ) := IsCyclotomicExtension.zeta_spec _ _ _
  let zu := (hz.isUnit (NeZero.ne _)).unit
  have hzu : (zu : K m) = zeta m := IsUnit.unit_spec _
  have hzG : zu ∈ G := Subgroup.subset_closure (Or.inr (Or.inl hzu) : zu ∈ circularGenerators m)
  have hneg : (-1 : (K m)ˣ) ∈ G := Subgroup.subset_closure (Or.inl rfl : (-1 : (K m)ˣ) ∈ circularGenerators m)
  have power_mem (v : (K m)ˣ) (hv : (v : K m) ^ (m : ℕ) = 1) : v ∈ G := by
    obtain ⟨i, _, hi⟩ := hz.eq_pow_of_pow_eq_one hv
    have heq : zu ^ i = v := Units.ext (by simpa only [Units.val_pow_eq_pow_val, hzu] using hi)
    exact heq ▸ G.pow_mem hzG i
  let _ : NeZero (orderOf (u : K m)) := ⟨hu.orderOf_pos.ne'⟩
  have hd := NumberField.Units.dvd_torsionOrder_of_isPrimitiveRoot (IsPrimitiveRoot.orderOf (u : K m))
  rw [IsCyclotomicExtension.Rat.torsionOrder_eq (n := (m : ℕ))] at hd
  split_ifs at hd with hm
  · exact power_mem u (orderOf_dvd_iff_pow_eq_one.mp hd)
  · have hh := orderOf_dvd_iff_pow_eq_one.mp hd
    rw [Nat.mul_comm, pow_mul, sq_eq_one_iff] at hh
    rcases hh with h | h
    · exact power_mem u h
    · have hminus : (-u : (K m)ˣ) ∈ G := power_mem _ (by
        change (-(u : K m)) ^ (m : ℕ) = 1
        rw [(Nat.not_even_iff_odd.mp hm).neg_pow, h, neg_neg])
      simpa using G.mul_mem hneg hminus

private theorem log_kernel_circular (m : ℕ+) (hm : 2 < (m : ℕ)) (S : Finset ℕ)
    (j : S) (u : (K m)ˣ) (hu : u ∈ integralUnits m)
    (hk : unitLog (fun a : S => embedding m a.val) u = 1) : u ∈ cyclotomicUnits m := by
  refine ⟨hu, torsion_mem_generators m u ?_⟩
  let φ := (embedding m j.val).toRingHom
  have hn : ‖φ u‖ = 1 := by
    have h := congrFun (congrArg Multiplicative.toAdd hk) j
    change Real.log ‖φ u‖ / Real.log 2 = 0 at h
    exact Real.eq_one_of_pos_of_log_eq_zero (norm_pos_iff.mpr ((map_ne_zero φ).mpr u.ne_zero))
      ((div_eq_zero_iff.mp h).resolve_right (Real.log_pos (by norm_num : (1:ℝ)<2)).ne')
  let _ : NumberField.IsCMField (K m) := IsCyclotomicExtension.Rat.isCMField (K m)
    (S := {(m : ℕ)}) ⟨m, Set.mem_singleton _, hm⟩
  have hconj : (u : K m) * NumberField.IsCMField.complexConj (K m) (u : K m) = 1 := by
    apply φ.injective
    rw [map_mul, NumberField.IsCMField.complexEmbedding_complexConj, Complex.mul_conj,
      ← Complex.sq_norm, hn, one_pow, Complex.ofReal_one, map_one]
  have hall (ψ : K m →+* ℂ) : ‖ψ u‖ = 1 := by
    have he := congrArg (fun x : K m => ‖ψ x‖) hconj
    simp only [map_mul, norm_mul, NumberField.IsCMField.complexEmbedding_complexConj,
      Complex.norm_conj, map_one, norm_one] at he
    nlinarith [norm_nonneg (ψ u)]
  have hint : IsIntegral ℤ (u : K m) := by
    obtain ⟨v,rfl⟩ := hu
    let _ : IsIntegralClosure (R m) ℤ (K m) :=
      IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton
        (IsCyclotomicExtension.zeta_spec (m : ℕ) ℚ (K m))
    exact (IsIntegralClosure.isIntegral_iff (A := R m)).mpr ⟨v.val,rfl⟩
  obtain ⟨n, hn, he⟩ := NumberField.Embeddings.pow_eq_one_of_norm_eq_one (K m) ℂ hint hall
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, he⟩

private theorem log_index (m : ℕ+) (hm : 2 < (m : ℕ)) (S : Finset ℕ) (hS : S.Nonempty) :
    (circularLattice m S).relIndex (unitLattice m S) =
      (cyclotomicUnits m).relIndex (integralUnits m) := by
  let f := unitLog (fun a : S => embedding m a.val)
  let C := cyclotomicUnits m
  let E := integralUnits m
  have hCE : C ≤ E := inf_le_left
  have saturated : ((C.map f).comap f) ⊓ E = C := by
    apply le_antisymm
    · intro u hu
      obtain ⟨v,hv,heq⟩ := hu.1
      have hk : f (u / v) = 1 := by rw [map_div, heq, div_self']
      obtain ⟨j,hj⟩ := hS
      have hquot := log_kernel_circular m hm S ⟨j,hj⟩ (u/v) (E.div_mem hu.2 (hCE hv)) hk
      simpa using C.mul_mem hquot hv
    · intro u hu
      exact ⟨Subgroup.mem_map_of_mem f hu, hCE hu⟩
  change (C.map f).relIndex (E.map f) = _
  rw [← Subgroup.relIndex_comap, ← Subgroup.inf_relIndex_right, saturated]

private lemma hasse_one (m : ℕ+) (hm : 2 < (m : ℕ)) (hp : IsPrimePow (m : ℕ))
    [IsCMField (K m)] : IsCMField.indexRealUnits (K m) = 1 := by
  let F := maximalRealSubfield (K m)
  let J := IsCMField.complexConj (K m)
  let z := zeta m
  have hz : IsPrimitiveRoot z (m : ℕ) := IsCyclotomicExtension.zeta_spec _ _ _
  have hz0 := hz.ne_zero (NeZero.ne _)
  let iz := hz.toInteger_isPrimitiveRoot.isUnit (NeZero.ne (m : ℕ))
  let zu := iz.unit
  have hzu : (zu : K m) = z := by
    change ((iz.unit.val : 𝓞 (K m)) : K m) = z
    rw [iz.unit_spec]; rfl
  have htor : zu ∈ NumberField.Units.torsion (K m) := by
    apply (CommGroup.mem_torsion _).mpr
    exact (IsPrimitiveRoot.coe_coe_iff.mp (hzu.symm ▸ hz)).isOfFinOrder (NeZero.ne _)
  have hneg : (-1 : (𝓞 (K m))ˣ) ∈ NumberField.Units.torsion (K m) :=
    (CommGroup.mem_torsion _).mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, by simp⟩)
  have hJ : J z = z⁻¹ := by
    simpa only [← hzu] using IsCMField.complexConj_torsion (K m) ⟨zu, htor⟩
  refine (IsCMField.indexRealUnits_eq_one_or_two (K m)).resolve_right ?_
  intro htwo
  have hidx := IsCMField.indexRealUnits_mul_eq (K m)
  rw [htwo] at hidx
  have hsur : Function.Surjective (IsCMField.unitsMulComplexConjInv (K m)) :=
    MonoidHom.range_eq_top.mp (Subgroup.index_eq_one.mp (by omega))
  obtain ⟨u,hu⟩ := hsur ⟨(-1) * zu, (NumberField.Units.torsion (K m)).mul_mem hneg htor⟩
  have hu0 : (u : K m) ≠ 0 := NumberField.Units.coe_ne_zero _
  have phase := congrArg (fun v : NumberField.Units.torsion (K m) => (v.val : K m)) hu
  change ((u * (IsCMField.unitsComplexConj (K m) u)⁻¹ : (𝓞 (K m))ˣ) : K m) =
    (((-1) * zu : (𝓞 (K m))ˣ) : K m) at phase
  simp only [NumberField.Units.coe_mul, map_units_inv, NumberField.Units.coe_neg_one] at phase
  change (u : K m) * (J (u : K m))⁻¹ = (-1 : K m) * (zu : K m) at phase
  rw [hzu, neg_one_mul, ← div_eq_mul_inv] at phase
  have he := (div_eq_iff (map_ne_zero J |>.mpr hu0)).mp phase
  let v := (z-1) / (u : K m)
  have hreal : J v = v := by
    dsimp only [v]
    rw [map_div₀, map_sub, map_one, hJ]
    field_simp [hu0, (map_ne_zero J).mpr hu0, hz0]
    linear_combination (1-z) * he
  let b : F := ⟨v, (IsCMField.complexConj_eq_self_iff (K m) v).mp hreal⟩
  have hsq : Algebra.norm ℚ v = (Algebra.norm ℚ b)^2 := by
    change Algebra.norm ℚ (algebraMap F (K m) b) = _
    rw [← Algebra.norm_norm (R := ℚ) (S := F), Algebra.norm_algebraMap,
      Algebra.IsQuadraticExtension.finrank_eq_two F (K m), map_pow]
  have hnorm : Algebra.norm ℚ (z-1) = (m : ℕ).minFac :=
    hz.sub_one_norm_isPrimePow hp (Polynomial.cyclotomic.irreducible_rat m.pos) (by omega)
  have hunit : |Algebra.norm ℚ (u : K m)| = 1 :=
    NumberField.Units.norm (K m) u
  have hprime : ¬ IsSquare (((m : ℕ).minFac : ℕ) : ℚ) :=
    fun h => (Nat.prime_iff.mp (Nat.minFac_prime (by omega : (m : ℕ) ≠ 1))).not_isSquare
      (Rat.isSquare_natCast_iff.mp h)
  have hn := congrArg (Algebra.norm ℚ) (show v * (u : K m) = z - 1 from div_mul_cancel₀ _ hu0)
  rw [map_mul, hsq, hnorm] at hn
  rcases (abs_eq (by norm_num : (0:ℚ) ≤ 1)).mp hunit with h | h
  · apply hprime
    refine ⟨Algebra.norm ℚ b, ?_⟩
    simpa [h, pow_two] using hn.symm
  · rw [h] at hn
    have hpos : (0 : ℚ) < (m : ℕ).minFac := by exact_mod_cast Nat.minFac_pos _
    nlinarith [sq_nonneg (Algebra.norm ℚ b)]

private lemma model_unit_range (m : ℕ+) :
    integralUnits m = (Units.map (algebraMap (𝓞 (K m)) (K m)).toMonoidHom).range := by
  let _ : IsIntegralClosure (R m) ℤ (K m) :=
    IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton
      (IsCyclotomicExtension.zeta_spec (m : ℕ) ℚ (K m))
  let e := IsIntegralClosure.equiv ℤ (R m) (K m) (𝓞 (K m))
  let eu := Units.mapEquiv e.toRingEquiv.toMulEquiv
  have comm (a : (R m)ˣ) :
      (Units.map (algebraMap (𝓞 (K m)) (K m)).toMonoidHom) (eu a) =
      (Units.map (R m).val.toMonoidHom) a := by
    apply Units.ext
    exact IsIntegralClosure.algebraMap_equiv ℤ (R m) (K m) (𝓞 (K m)) a.val
  apply le_antisymm
  · rintro _ ⟨a,rfl⟩
    exact ⟨eu a, comm a⟩
  · rintro _ ⟨b,rfl⟩
    obtain ⟨a,rfl⟩ := eu.surjective b
    exact ⟨a, (comm a).symm⟩

theorem solution (m : ℕ+) (hm : 2 < (m : ℕ)) (hp : IsPrimePow (m : ℕ))
    (S : Finset ℕ) (hS : S.Nonempty) :
    let Eplus := (NumberField.IsCMField.realUnits (K m)).map
      (Units.map (algebraMap (𝓞 (K m)) (K m)).toMonoidHom)
    (circularLattice m S).relIndex (unitLattice m S) =
      ((cyclotomicUnits m) ⊓ Eplus).relIndex Eplus := by
  let _ : IsCMField (K m) := IsCyclotomicExtension.Rat.isCMField (K m)
    (S := {(m : ℕ)}) ⟨m, Set.mem_singleton _, hm⟩
  let g := Units.map (algebraMap (𝓞 (K m)) (K m)).toMonoidHom
  let Eplus := (IsCMField.realUnits (K m)).map g
  let C := cyclotomicUnits m
  have hrange : integralUnits m = g.range := model_unit_range m
  have htor : (NumberField.Units.torsion (K m)).map g ≤ C := by
    rintro _ ⟨v,hv,rfl⟩
    refine ⟨hrange ▸ ⟨v,rfl⟩, torsion_mem_generators m _ ?_⟩
    exact ((Units.coeHom (K m)).comp g).isOfFinOrder ((CommGroup.mem_torsion _).mp hv)
  have htop : IsCMField.realUnits (K m) ⊔ NumberField.Units.torsion (K m) = ⊤ :=
    Subgroup.index_eq_one.mp (hasse_one m hm hp)
  have hfac : integralUnits m = Eplus ⊔ C := by
    apply le_antisymm
    · rw [hrange, MonoidHom.range_eq_map, ← htop, Subgroup.map_sup]
      exact sup_le_sup_left htor Eplus
    · refine sup_le ?_ inf_le_left
      exact hrange ▸ Subgroup.map_le_range _ _
  calc
    _ = C.relIndex (integralUnits m) := log_index m hm S hS
    _ = C.relIndex (Eplus ⊔ C) := congrArg C.relIndex hfac
    _ = C.relIndex Eplus := Subgroup.relIndex_sup_right Eplus C
    _ = (C ⊓ Eplus).relIndex Eplus := (Subgroup.inf_relIndex_right C Eplus).symm
