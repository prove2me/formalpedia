-- Prove2me | solution 1 for UpperTheory.V.X.corX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:57:01.983899+00:00
-- url     : https://prove2.me/submissions/85e81cdd-fe22-49a0-b411-8096c272d5a0

import Definitions.hex_eb.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_UnramifiedCocycleIsCoboundaryOfBernoulliUnit
import Definitions.hex_f0.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_Counts
import Definitions.hex_2c.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_LemmaK
import Definitions.hex_82.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsFacts
import Definitions.hex_a7.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsOnto
import Definitions.hex_79.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_BernoulliNumbers_Condmap
import Definitions.hex_95.hex_e9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsPrimitiveRootPow_85cddf4c39d1fc1a
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_50.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_ChrInvNeg
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_58.hex_40.Thm_Formalism_HC_An_Induces_unique
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ef.hex_47.Thm_GlobalTheory_CycInertial_coe_gen
import Theorems.hex_7e.hex_0d.Thm_GlobalTheory_CycInertial_main
import Theorems.hex_e5.hex_81.Thm_GlobalTheory_InertiaLift_main
import Theorems.hex_be.hex_86.Thm_GlobalTheory_Published_PoitouTateDuality_odd
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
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
import Theorems.hex_d5.hex_4c.Thm_UpperTheory_V_B5_InPow_mul
import Theorems.hex_7d.hex_1c.Thm_UpperTheory_V_B5_InPow_zero
import Theorems.hex_87.hex_db.Thm_UpperTheory_V_B5_dirOf_unit
import Theorems.hex_d4.hex_48.Thm_UpperTheory_V_B5_ev_single
import Theorems.hex_93.hex_ce.Thm_UpperTheory_V_Bern_b_condmap
import Theorems.hex_9f.hex_e8.Thm_UpperTheory_V_Chr_clsFacts
import Theorems.hex_f5.hex_08.Thm_UpperTheory_V_Chr_clsOnto
import Theorems.hex_f2.hex_6a.Thm_UpperTheory_V_Chr_cls_spec
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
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
attribute [local simp] GlobalTheory.CycInertial.coe_gen
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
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
attribute [local simp] UpperTheory.V.B5.dirOf_unit
attribute [local simp] UpperTheory.V.B5.ev_single


section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.V.Odd UpperTheory.V.ML UpperTheory.V.X
private theorem cls_onto {Ω : Type} [Field Ω] [inst : Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (N : ℕ) [NeZero N] :
    Function.Surjective (Chr.cls ℚ Ω N) := by
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ Ω).injective
  obtain rfl : inst = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  exact (Chr.clsOnto Ω N).1
private theorem red_chi {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (l : ℕ) [Fact l.Prime]
    {O k : Type} [CommRing O] [Algebra ℤ_[l] O] [Field k] [CharP k l] (red : O →+* k) (g : G ℚ Ω)
    (h : ∀ t : Ω, t ^ l = 1 → g t = t) : red (chiO ℚ Ω l O g : O) = 1 := by
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ Ω).injective
  haveI : NeZero l := ⟨(Fact.out : l.Prime).ne_zero⟩
  haveI hE : ∀ i, HasEnoughRootsOfUnity Ω (l ^ i) := fun i => inferInstance
  have hpow : ∀ t : Ω, t ^ l ^ 1 = 1 → t ^ (1 : ZMod (l ^ 1)).val = t := by
    intro t ht
    rw [ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod _ ht, pow_one]
  have h1 : (cyclotomicCharacter Ω l g.toRingEquiv).val.toZModPow 1 = 1 := by
    rw [cyclotomicCharacter.toZModPow]
    refine (modularCyclotomicCharacter.unique Ω _ _ fun t ht => ?_).symm
    have ht' : (t : Ω) ^ l ^ 1 = 1 := by
      rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).1 ht, Units.val_one]
    rw [hpow _ ht']
    exact h _ (by rwa [pow_one] at ht')
  rw [← sub_eq_zero, ← map_one (PadicInt.toZModPow (p := l) 1), ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    pow_one, Ideal.mem_span_singleton] at h1
  obtain ⟨y, hy⟩ := h1
  have e : (chiO ℚ Ω l O g : O) = algebraMap ℤ_[l] O (cyclotomicCharacter Ω l g.toRingEquiv).val := rfl
  rw [e, sub_eq_iff_eq_add.1 hy]
  simp
private theorem prodX_unit {R : Type} [CommRing R] {f n : ℕ} (φ : DirichletCharacter R f) (ξ : DirichletCharacter R (2 ^ n))
    (u : (ZMod (f * 2 ^ n))ˣ) :
    prodX φ ξ (u : ZMod (f * 2 ^ n)) = φ (ZMod.cast (u : ZMod (f * 2 ^ n))) * ξ (ZMod.cast (u : ZMod (f * 2 ^ n))) := by
  rw [prodX, MulChar.mul_apply, DirichletCharacter.changeLevel_eq_cast_of_dvd, DirichletCharacter.changeLevel_eq_cast_of_dvd]
private theorem prodX_map {R S : Type} [CommRing R] [CommRing S] (j : R →+* S) {f n : ℕ} (φ : DirichletCharacter R f)
    (ξ : DirichletCharacter R (2 ^ n)) : (prodX φ ξ).ringHomComp j = prodX (φ.ringHomComp j) (ξ.ringHomComp j) := by
  ext u
  rw [MulChar.ringHomComp_apply, prodX_unit, prodX_unit, map_mul, MulChar.ringHomComp_apply, MulChar.ringHomComp_apply]
private theorem prodX_inv {R : Type} [CommRing R] {f n : ℕ} (φ : DirichletCharacter R f)
    (ξ : DirichletCharacter R (2 ^ n)) : (prodX φ ξ)⁻¹ = prodX φ⁻¹ ξ⁻¹ := by
  rw [prodX, prodX, mul_inv, map_inv, map_inv]
private theorem chr_inv_neg {R : Type} [CommRing R] {N : ℕ} (χ : DirichletCharacter R N) : χ⁻¹ (-1) = χ (-1) := by
  rw [MulChar.inv_apply]
  congr 1
  have : ((-1 : (ZMod N)ˣ) : ZMod N) = -1 := by simp
  rw [← this, Ring.inverse_unit]
  simp
private theorem xd_inv {l d : ℕ} {R : Type} [CommRing R] {f n : ℕ} {φ : DirichletCharacter R f}
    {ξ : DirichletCharacter R (2 ^ n)} (h : XData l d φ ξ) : XData l d φ⁻¹ ξ⁻¹ where
  d_pos := h.d_pos
  four := h.four
  f_odd := h.f_odd
  prim := by rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]; exact h.prim
  ord := by rw [orderOf_inv]; exact h.ord
  prim2 := by rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]; exact h.prim2
  big := h.big
  odd := by rw [chr_inv_neg, chr_inv_neg]; exact h.odd
private theorem xd_map {l d : ℕ} {R S : Type} [CommRing R] [CommRing S] (j : R →+* S) (hj : Function.Injective j) {f n : ℕ}
    {φ : DirichletCharacter R f} {ξ : DirichletCharacter R (2 ^ n)} (h : XData l d φ ξ) :
    XData l d (φ.ringHomComp j) (ξ.ringHomComp j) := by
  haveI : NeZero f := ⟨h.f_odd.pos.ne'⟩
  refine ⟨h.d_pos, h.four, h.f_odd, ?_, ?_, ?_, h.big, ?_⟩
  · rw [DirichletCharacter.isPrimitive_def, (Bern.b_condmap j hj φ).1]; exact h.prim
  · rw [orderOf_dvd_iff_pow_eq_one, MulChar.ringHomComp_pow, orderOf_dvd_iff_pow_eq_one.1 h.ord, MulChar.ringHomComp_one]
  · rw [DirichletCharacter.isPrimitive_def, (Bern.b_condmap j hj ξ).1]; exact h.prim2
  · rw [MulChar.ringHomComp_apply, MulChar.ringHomComp_apply, ← map_mul, h.odd, map_neg, map_one]
private theorem xd_pos {l d : ℕ} (hl : l.Prime) (hd : 0 < d) : 0 < l ^ d - 1 :=
  Nat.sub_pos_of_lt (Nat.one_lt_pow hd.ne' hl.one_lt)
private theorem xd_ne_two {l d : ℕ} (hd : 0 < d) (h : 4 ∣ l ^ d - 1) : l ≠ 2 := by
  rintro rfl
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have : 0 < 2 ^ e := by positivity
  rw [pow_succ] at h
  omega
private theorem xi_pow {R : Type} [CommRing R] {n : ℕ} (ξ : DirichletCharacter R (2 ^ n)) (u : (ZMod (2 ^ n))ˣ) :
    ξ (u : ZMod (2 ^ n)) ^ 2 ^ n = 1 := by
  have h1 : Nat.totient (2 ^ n) ∣ 2 ^ n := by
    rcases n with _ | m
    · simp
    · rw [Nat.totient_prime_pow_succ Nat.prime_two]; simp [pow_succ]
  obtain ⟨e, he⟩ := h1
  rw [← map_pow, ← Units.val_pow_eq_pow_val]
  conv_lhs => enter [2, 1, 2]; rw [he]
  rw [pow_mul, ZMod.pow_totient, one_pow, Units.val_one, map_one]
private theorem xd_ord {l d : ℕ} (hl : l.Prime) {R : Type} [CommRing R] {f n : ℕ}
    {φ : DirichletCharacter R f} {ξ : DirichletCharacter R (2 ^ n)} (h : XData l d φ ξ) : ¬ l ∣ orderOf (prodX φ ξ) := by
  have h1 : ξ ^ 2 ^ n = 1 := by
    ext u
    rw [MulChar.pow_apply_coe, xi_pow, MulChar.one_apply_coe]
  have h2 : prodX φ ξ ^ ((l ^ d - 1) * 2 ^ n) = 1 := by
    rw [prodX, mul_pow, ← map_pow, ← map_pow, pow_mul, orderOf_dvd_iff_pow_eq_one.1 h.ord, pow_mul', h1]
    simp
  intro hd
  rcases (Nat.Prime.dvd_mul hl).1 (hd.trans (orderOf_dvd_of_pow_eq_one h2)) with h3 | h3
  · have h4 : l ∣ l ^ d := dvd_pow_self l h.d_pos.ne'
    have h5 := (Nat.dvd_sub_iff_right (Nat.one_le_pow d l hl.pos) h4).1 h3
    exact hl.one_lt.ne' (Nat.dvd_one.1 h5)
  · exact xd_ne_two h.d_pos h.four ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).1 (hl.dvd_of_dvd_pow h3))
private theorem neg_one_of {R : Type} [CommRing R] [IsDomain R] (x : R) (hx : x ≠ 1) :
    ∀ m : ℕ, x ^ 2 ^ m = 1 → ∃ j : ℕ, x ^ j = -1 := by
  intro m
  induction m with
  | zero => intro h; exact absurd (by simpa using h) hx
  | succ m ih =>
    intro h
    rw [pow_succ, pow_mul, pow_two, mul_self_eq_one_iff] at h
    exact h.elim ih fun h => ⟨_, h⟩
private theorem xd_neg {l d : ℕ} (hl : l.Prime) {R : Type} [CommRing R] [IsDomain R] {f n : ℕ}
    {φ : DirichletCharacter R f} {ξ : DirichletCharacter R (2 ^ n)} (h : XData l d φ ξ) :
    ∃ b : (ZMod (2 ^ n))ˣ, ξ (b : ZMod (2 ^ n)) = -1 := by
  have h0 : 1 ≤ (l ^ d - 1).factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization (xd_pos hl h.d_pos).ne').1 (dvd_trans (by norm_num) h.four)
  have h1 : 4 ≤ 2 ^ n := by
    refine le_trans ?_ h.big
    calc 4 = 1 * 4 ^ 1 := by norm_num
      _ ≤ _ := Nat.mul_le_mul h.f_odd.pos (Nat.pow_le_pow_right (by norm_num) h0)
  have h2 : ξ ≠ 1 := by
    rintro rfl
    have := h.prim2
    rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one] at this
    omega
  obtain ⟨u, hu⟩ := MulChar.ne_one_iff.1 h2
  obtain ⟨j, hj⟩ := neg_one_of _ hu n (xi_pow ξ u)
  exact ⟨u ^ j, by rw [Units.val_pow_eq_pow_val, map_pow, hj]⟩
private theorem xd_gal {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] {l d : ℕ} (hl : l.Prime) {R : Type} [CommRing R]
    [IsDomain R] {f n : ℕ} [NeZero (f * 2 ^ n)] {φ : DirichletCharacter R f} {ξ : DirichletCharacter R (2 ^ n)}
    (h : XData l d φ ξ) :
    ∃ g : G ℚ Ω, (∀ t : Ω, t ^ l = 1 → g t = t) ∧ (Chr.dirG ℚ Ω (prodX φ ξ) g : R) = -1 := by
  obtain ⟨b, hb⟩ := xd_neg hl h
  have hodd : Odd (l * f) := (hl.odd_of_ne_two (xd_ne_two h.d_pos h.four)).mul h.f_odd
  have hco : (l * f).Coprime (2 ^ n) := (Nat.coprime_two_right.2 hodd).pow_right n
  obtain ⟨a, ha1, ha2⟩ := Nat.chineseRemainder hco 1 (b : ZMod (2 ^ n)).val
  have hc : a.Coprime (l * f * 2 ^ n) := by
    refine Nat.Coprime.mul_right ?_ ?_
    · rw [Nat.Coprime, ha1.gcd_eq]; simp
    · rw [Nat.Coprime, ha2.gcd_eq]; exact ZMod.val_coe_unit_coprime b
  haveI : NeZero (l * f * 2 ^ n) := ⟨mul_ne_zero hodd.pos.ne' (by positivity)⟩
  obtain ⟨g, hg⟩ := cls_onto (Ω := Ω) (l * f * 2 ^ n) (ZMod.unitOfCoprime a hc)
  refine ⟨g, fun t ht => ?_, ?_⟩
  · have hM : t ^ (l * f * 2 ^ n) = 1 := by rw [mul_assoc, pow_mul, ht, one_pow]
    rw [Chr.cls_spec _ g t hM, hg, ZMod.coe_unitOfCoprime, ZMod.val_natCast, ← pow_eq_pow_mod _ hM,
      pow_eq_pow_mod _ ht, ha1.of_mul_right f, ← pow_eq_pow_mod _ ht, pow_one]
  · have hd : f * 2 ^ n ∣ l * f * 2 ^ n := by rw [mul_assoc]; exact dvd_mul_left _ _
    have e1 : ((Chr.cls ℚ Ω (f * 2 ^ n) g : (ZMod (f * 2 ^ n))ˣ) : ZMod (f * 2 ^ n)) = a := by
      rw [← (Chr.clsFacts ℚ Ω (l * f * 2 ^ n)).2.1 _ hd, MonoidHom.comp_apply, hg, ZMod.unitsMap_val,
        ZMod.coe_unitOfCoprime, ZMod.cast_natCast hd]
    rw [Chr.dirG, MonoidHom.comp_apply, MulChar.coe_toUnitHom, prodX_unit, e1, ZMod.cast_natCast (dvd_mul_right _ _),
      ZMod.cast_natCast (dvd_mul_left _ _), (ZMod.natCast_eq_natCast_iff _ _ _).2 (ha1.of_mul_left l),
      (ZMod.natCast_eq_natCast_iff _ _ _).2 ha2, ZMod.natCast_zmod_val, hb]
    simp
private theorem main (hX : LemmaX) (h16 : UnramifiedCocycleIsCoboundaryOfBernoulliUnit) (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (l : ℕ) [Fact l.Prime]
    (c : HV.Coef l) (k : Type) [Field k] [CharP k l] (red : c.O →+* k) (d f n : ℕ) [NeZero (f * 2 ^ n)]
    (φ : DirichletCharacter c.O f) (ξ : DirichletCharacter c.O (2 ^ n)) (h : XData l d φ ξ) (z : G ℚ Ω → k)
    (hz : IsCoc (redChar Ω red (prodX φ ξ)) z) (hu : UnrEv l (redChar Ω red (prodX φ ξ)) z) :
    ∃ m : k, ∀ g, z g = (redChar Ω red (prodX φ ξ) g : k) * m - m := by
  have hl : l.Prime := Fact.out
  have h2 := xd_ne_two h.d_pos h.four
  obtain ⟨g, hg1, hg2⟩ := xd_gal (Ω := Ω) hl h
  have hne : (-1 : k) ≠ 1 := by
    intro e
    have : ((2 : ℕ) : k) = 0 := by rw [Nat.cast_ofNat, ← one_add_one_eq_two]; nth_rewrite 1 [← e]; simp
    exact h2 ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).1 ((CharP.cast_eq_zero_iff k l 2).1 this))
  have hg3 : (redChar Ω red (prodX φ ξ) g : k) = -1 := by
    have : (redChar Ω red (prodX φ ξ) g : k) = red (Chr.dirG ℚ Ω (prodX φ ξ) g : c.O) := rfl
    rw [this, hg2, map_neg, map_one]
  refine h16 Ω l h2 c k red _ (prodX φ ξ) (fun e => hne ?_) (xd_ord hl h) ⟨g, ?_⟩ ?_ z hz hu
  · rw [← hg3, e, redChar, Chr.dirG]
    simp
  · rw [hg3, red_chi l red g hg1]; exact hne
  · rw [prodX_inv, prodX_map]
    exact hX l d f n _ _ (xd_map _ Subtype.val_injective (xd_inv h))
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.V.Odd UpperTheory.V.ML UpperTheory.V.X
namespace UpperTheory.V.X
theorem _root_.solution :
    LemmaX → UnramifiedCocycleIsCoboundaryOfBernoulliUnit → CorX := by
  intro hX h16 Ω _ _ _ l _ c k _ _ red d f n _ φ ξ h γ hγ z hz hu
  rcases hγ with rfl | rfl
  · exact main hX h16 Ω l c k red d f n φ ξ h z hz hu
  · have e : (redChar Ω red (prodX φ ξ))⁻¹ = redChar Ω red (prodX φ⁻¹ ξ⁻¹) := by
      rw [← prodX_inv, inv_eq_iff_mul_eq_one]
      ext g
      have : ∀ χ : DirichletCharacter c.O (f * 2 ^ n), (redChar Ω red χ g : k) = red (χ (Chr.cls ℚ Ω (f * 2 ^ n) g : (ZMod (f * 2 ^ n))ˣ)) :=
        fun χ => congrArg red (MulChar.coe_toUnitHom χ _)
      rw [MonoidHom.mul_apply, Units.val_mul, this, this, ← map_mul, ← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply_coe]
      simp
    rw [e] at hz hu ⊢
    exact main hX h16 Ω l c k red d f n _ _ (xd_inv h) z hz hu
end UpperTheory.V.X
