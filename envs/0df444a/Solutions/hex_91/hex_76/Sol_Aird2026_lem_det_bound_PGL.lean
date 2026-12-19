-- Prove2me | solution 1 for Aird2026.lem_det_bound_PGL
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:15:32.392378+00:00
-- url     : https://prove2.me/submissions/01f78cad-4394-4ef0-b23d-3f03974faba8

import Definitions.hex_67.hex_f2.Def_Aird2026_Defs
import Mathlib

open Aird2026

open Matrix
open scoped MatrixGroups

private lemma grank_eq (G : Type) [Group G] [Finite G] : grank G = Group.rank G := by
  obtain ⟨s, hs, ht⟩ := Group.rank_spec G
  have h : Group.rank G ∈ {k : ℕ | ∃ S : Finset G, S.card = k ∧ Subgroup.closure (S : Set G) = ⊤} :=
    ⟨s, hs, ht⟩
  refine le_antisymm (csInf_le (OrderBot.bddBelow _) h) (le_csInf ⟨_, h⟩ ?_)
  rintro _ ⟨t, rfl, htop⟩
  exact Group.rank_le htop

private def Bounds (G : Type) [Group G] [Finite G] (r : ℕ) : Prop :=
  Group.rank G ≤ r ∧ ∃ (H : Type) (_ : CommGroup H) (_ : Finite H) (f : G →* H),
    Function.Surjective f ∧ (∀ h : H, h ^ 2 = 1) ∧ Nat.card H = 2 ^ r

private lemma lower {G H : Type} [Group G] [Finite G] [CommGroup H] [Finite H]
    {r : ℕ} (f : G →* H) (hf : Function.Surjective f) (he : ∀ h : H, h ^ 2 = 1)
    (hc : Nat.card H = 2 ^ r) : r ≤ Group.rank G := by
  refine le_trans ?_ (Group.rank_le_of_surjective f hf)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [← hc]
  exact Nat.le_of_dvd (by positivity) (card_dvd_exponent_pow_rank' H he)

private lemma cyclicBound (G : Type) [CommGroup G] [Finite G] (hc : IsCyclic G)
    (he : 2 ∣ Nat.card G) : Bounds G 1 := by
  classical
  constructor
  · obtain ⟨x, hx⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hc
    have ht : Subgroup.closure (↑({x} : Finset G) : Set G) = ⊤ := by
      simpa [Subgroup.zpowers_eq_closure] using hx
    simpa using Group.rank_le ht
  · let K := (powMonoidHom 2 : G →* G).range
    refine ⟨G ⧸ K, inferInstance, inferInstance, QuotientGroup.mk' K,
      QuotientGroup.mk'_surjective K, ?_, ?_⟩
    · intro h
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective K h
      rw [← map_pow]
      exact (QuotientGroup.eq_one_iff (x ^ 2)).mpr ⟨x, rfl⟩
    · change K.index = _
      rw [IsCyclic.index_powMonoidHom_range, Nat.gcd_eq_right he, pow_one]

private lemma twoBound (k : ℕ) : Bounds (ZMod (2 ^ (k + 3)))ˣ 2 := by
  classical
  let G := (ZMod (2 ^ (k + 3)))ˣ
  constructor
  · let x : G := ZMod.unitOfCoprime 5 (Nat.gcd_pow_right_of_gcd_eq_one rfl)
    have hx : orderOf x = 2 ^ (k + 1) := by
      rw [← orderOf_units]
      exact ZMod.orderOf_five (k + 1)
    have hi : (Subgroup.zpowers x).index = 2 := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < Nat.card (Subgroup.zpowers x) from Nat.card_pos)
      rw [Subgroup.card_mul_index, Nat.card_zpowers, hx, Nat.card_eq_fintype_card,
        ZMod.card_units_eq_totient, Nat.totient_prime_pow Nat.prime_two (by omega)]
      simp [pow_succ]
    obtain ⟨y, hy⟩ := Subgroup.index_dvd_two_iff.mp (dvd_of_eq hi)
    let s : Finset G := {x, y}
    let K := Subgroup.closure (s : Set G)
    have hxK : Subgroup.zpowers x ≤ K := Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp [s]))
    have hyK : y ∈ K := Subgroup.subset_closure (by simp [s])
    have ht : K = ⊤ := by
      apply top_unique
      intro b _
      rcases hy b with h | h
      · exact (K.mul_mem_cancel_right hyK).mp (hxK h)
      · exact hxK h
    exact (Group.rank_le (S := s) ht).trans (Finset.card_le_two)
  · have hd : 8 ∣ 2 ^ (k + 3) := Nat.pow_dvd_pow 2 (show 3 ≤ k + 3 by omega)
    refine ⟨(ZMod 8)ˣ, inferInstance, inferInstance, ZMod.unitsMap hd,
      ZMod.unitsMap_surjective hd, ?_, ?_⟩
    · decide
    · rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]; decide

private lemma combine {G A B : Type} [Group G] [Group A] [Group B] [Finite G] [Finite A] [Finite B]
    {r s : ℕ} (e : G ≃* A × B) (ha : Bounds A r) (hb : Bounds B s) : Bounds G (r + s) := by
  classical
  obtain ⟨ar, H, hH, fH, f, hf, h2, hc⟩ := ha
  obtain ⟨br, J, hJ, fJ, g, hg, j2, jc⟩ := hb
  constructor
  · rw [Group.rank_congr e]
    obtain ⟨u, hu, hu'⟩ := Group.rank_spec A
    obtain ⟨v, hv, hv'⟩ := Group.rank_spec B
    let i := MonoidHom.inl A B
    let j := MonoidHom.inr A B
    let w := u.image i ∪ v.image j
    let K := Subgroup.closure (w : Set (A × B))
    have hi : ⊤ ≤ K.comap i := by
      rw [← hu']
      rw [Subgroup.closure_le]
      intro a ha
      exact Subgroup.subset_closure (Finset.mem_union_left _ (Finset.mem_image_of_mem i ha))
    have hj : ⊤ ≤ K.comap j := by
      rw [← hv']
      rw [Subgroup.closure_le]
      intro b hb
      exact Subgroup.subset_closure (Finset.mem_union_right _ (Finset.mem_image_of_mem j hb))
    have ht : K = ⊤ := by
      apply top_unique
      rintro ⟨a,b⟩ _
      have h : (a,1) * (1,b) ∈ K := K.mul_mem (hi (show a ∈ ⊤ from trivial)) (hj (show b ∈ ⊤ from trivial))
      simpa using h
    exact (Group.rank_le (S := w) ht).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (Finset.card_image_le.trans (hu.le.trans ar))
        (Finset.card_image_le.trans (hv.le.trans br))))
  · refine ⟨H × J, inferInstance, inferInstance, (f.prodMap g).comp e.toMonoidHom,
      ?_, fun z => Prod.ext (h2 z.1) (j2 z.2), by rw [Nat.card_prod, hc, jc, pow_add]⟩
    rintro ⟨a,b⟩
    obtain ⟨x, rfl⟩ := hf a
    obtain ⟨y, rfl⟩ := hg b
    exact ⟨e.symm (x,y), by simp⟩

private lemma unitQuotient (m : ℕ) (hm : 1 < m) :
    letI : NeZero m := ⟨by omega⟩
    ∃ d, Bounds (ZMod m)ˣ d := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero | one => omega
  | coprime a b ha hb hab ia ib =>
    have : NeZero a := ⟨by omega⟩
    have : NeZero b := ⟨by omega⟩
    obtain ⟨r, ar⟩ := ia ha
    obtain ⟨s, bs⟩ := ib hb
    exact ⟨r + s, combine ((Units.mapEquiv (ZMod.chineseRemainder hab).toMulEquiv).trans .prodUnits)
      ar bs⟩
  | prime_pow p k hp hk =>
    have : NeZero p := ⟨hp.ne_zero⟩
    by_cases h : p = 2
    · subst p
      match k with
      | 0 => omega
      | 1 =>
        have : Subsingleton (ZMod (2 ^ 1))ˣ := ⟨by decide⟩
        exact ⟨0, (Group.rank_eq_zero _).le, (ZMod (2^1))ˣ, inferInstance, inferInstance,
          MonoidHom.id (ZMod (2^1))ˣ, Function.surjective_id, fun _ => Subsingleton.elim _ _, by simp⟩
      | 2 =>
        refine ⟨1, cyclicBound _ ZMod.isCyclic_units_four ?_⟩
        rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]; decide
      | k + 3 => exact ⟨2, twoBound k⟩
    · have h2 : ¬2 ∣ p ^ k := by
        intro hd
        exact h ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.prime_two.dvd_of_dvd_pow hd)).symm
      refine ⟨1, cyclicBound _ (ZMod.isCyclic_units_of_prime_pow p hp h k) ?_⟩
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, ← even_iff_two_dvd]
      exact Nat.totient_even (by omega)

private lemma two_le_rank {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    {G : Type} [Group G] [Finite G] (f : GLnm n m →* G)
    (hf : f.ker ≤ Subgroup.center (GLnm n m)) : 2 ≤ Group.rank G := by
  classical
  by_contra! h
  have : IsCyclic G := by
    obtain ⟨s, hs, ht⟩ := Group.rank_spec G
    rcases (show s.card = 0 ∨ s.card = 1 by omega) with h0 | h1
    · have : Subsingleton G := Group.rank_eq_zero_iff.mp (by omega)
      infer_instance
    · obtain ⟨g, rfl⟩ := Finset.card_eq_one.mp h1
      exact isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g, by simpa [Subgroup.zpowers_eq_closure] using ht⟩
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i,j]
  let A : GLnm n m := GeneralLinearGroup.mk'' (transvection i j 1)
    (by rw [det_transvection_of_ne _ _ hij]; exact isUnit_one)
  let B : GLnm n m := GeneralLinearGroup.mk'' (transvection j i 1)
    (by rw [det_transvection_of_ne _ _ hij.symm]; exact isUnit_one)
  have hab := (f.isMulCommutative_of_isCyclic_of_ker_le_center hf).is_comm.comm A B
  have he := congrArg (fun X : GLnm n m => X.val i i) hab
  have : Fact (1 < m) := ⟨hm⟩
  change (transvection i j (1 : ZMod m) * transvection j i (1 : ZMod m)) i i =
    (transvection j i (1 : ZMod m) * transvection i j (1 : ZMod m)) i i at he
  rw [transvection_mul_apply_same, transvection_mul_apply_of_ne _ _ _ _ hij] at he
  simp [transvection, Matrix.one_apply, Matrix.single_apply, hij, hij.symm] at he

private abbrev Bit := Multiplicative (ZMod 2)

private def parity (a b c d : ZMod 2) : Bit :=
  Multiplicative.ofAdd (if a = d ∧ (b ≠ 0 ∨ c ≠ 0) then 1 else 0)

set_option maxHeartbeats 2000000 in
private lemma parity_mul : ∀ a b c d x y z w : ZMod 2,
    a*d-b*c = 1 → x*w-y*z = 1 →
    parity (a*x+b*z) (a*y+b*w) (c*x+d*z) (c*y+d*w) = parity a b c d * parity x y z w := by
  decide

private lemma binary_unit (x : (ZMod 2)ˣ) : (x : ZMod 2) = 1 := by
  revert x
  decide

private def sign2 {m : ℕ} (h : 2 ∣ m) : GLnm 2 m →* Bit :=
  let r := ZMod.castHom h (ZMod 2)
  { toFun := fun A => parity (r (A.val 0 0)) (r (A.val 0 1)) (r (A.val 1 0)) (r (A.val 1 1))
    map_one' := by simp only [Units.val_one, Matrix.one_apply]; norm_num; decide
    map_mul' := by
      intro A B
      have hd (M : GLnm 2 m) : r (M.val 0 0) * r (M.val 1 1) - r (M.val 0 1) * r (M.val 1 0) = 1 := by
        rw [← map_mul, ← map_mul, ← map_sub, ← Matrix.det_fin_two]
        exact binary_unit (Units.map r.toMonoidHom (GeneralLinearGroup.det M))
      simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul]
      exact parity_mul _ _ _ _ _ _ _ _ (hd A) (hd B) }

private lemma sign_scalar {m : ℕ} (h : 2 ∣ m) (u : (ZMod m)ˣ) :
    sign2 h (GeneralLinearGroup.scalar (Fin 2) u) = 1 := by
  have h1 : ZMod.castHom h (ZMod 2) u.val = 1 := binary_unit (ZMod.unitsMap h u)
  simp only [sign2, MonoidHom.coe_mk, OneHom.coe_mk, GeneralLinearGroup.coe_scalar,
    Matrix.scalar_apply, Matrix.diagonal_apply]
  norm_num [h1]
  decide

private lemma extra {m : ℕ} (h : 2 ∣ m) {H : Type} [CommGroup H]
    (f : (ZMod m)ˣ →* H) (hf : Function.Surjective f) :
    Function.Surjective (((f.comp GeneralLinearGroup.det).prod (sign2 h)) : GLnm 2 m →* H × Bit) := by
  let F := ((f.comp GeneralLinearGroup.det).prod (sign2 h) : GLnm 2 m →* H × Bit)
  let T : GLnm 2 m := GeneralLinearGroup.mk'' (transvection 0 1 1)
    (by rw [det_transvection_of_ne _ _ (by decide)]; exact isUnit_one)
  have ht : GeneralLinearGroup.det T = 1 := by
    apply Units.ext
    exact det_transvection_of_ne _ _ (by decide : (0 : Fin 2) ≠ 1) _
  have ht' : sign2 h T = Multiplicative.ofAdd 1 := by
    have hT : T.val = transvection 0 1 1 := rfl
    simp only [sign2, MonoidHom.coe_mk, OneHom.coe_mk, hT,
      transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
    norm_num [-ZMod.castHom_apply]
    decide
  have hit (b : Bit) : ∃ X, F X = (1,b) := by
    rcases (show ∀ z : Bit, z = 1 ∨ z = Multiplicative.ofAdd 1 by decide) b with rfl | rfl
    · exact ⟨1, map_one F⟩
    · exact ⟨T, Prod.ext (by change f (GeneralLinearGroup.det T) = 1; rw [ht, map_one]) ht'⟩
  rintro ⟨a,b⟩
  obtain ⟨u, rfl⟩ := hf a
  obtain ⟨A, ha⟩ := GeneralLinearGroup.det_surjective (n := Fin 2) u
  obtain ⟨X, hx⟩ := hit ((sign2 h A)⁻¹ * b)
  refine ⟨A * X, ?_⟩
  change F (A * X) = _
  rw [map_mul, hx]
  change (f (GeneralLinearGroup.det A) * 1, sign2 h A * ((sign2 h A)⁻¹ * b)) = _
  rw [ha, mul_one, mul_inv_cancel_left]

private lemma bit_square : ∀ b : Bit, b ^ 2 = 1 := by decide
private lemma bit_card : Nat.card Bit = 2 := by rw [Nat.card_eq_fintype_card]; decide

theorem solution (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    max 2 (projUnitRank n m + delta n m) ≤ grank (PGLnm n m) := by
  have : NeZero n := ⟨by omega⟩
  have : NeZero m := ⟨by omega⟩
  have : Finite (PGLnm n m) := Finite.of_surjective _ ProjGenLinGroup.mk_surjective
  rw [projUnitRank, grank_eq, grank_eq]
  apply max_le
  · apply two_le_rank hn hm ProjGenLinGroup.mk
    rw [ProjGenLinGroup.ker_mk]
  unfold delta
  split
  · next h =>
      obtain ⟨rfl, hd⟩ := h
      obtain ⟨r, hu, H, hH, fH, f, hf, he, hc⟩ := unitQuotient m hm
      let F := ((f.comp GeneralLinearGroup.det).prod (sign2 hd) : GLnm 2 m →* H × Bit)
      have hk : F.comp (GeneralLinearGroup.scalar (Fin 2)) = 1 := by
        apply MonoidHom.ext
        intro x
        refine Prod.ext ?_ (sign_scalar hd x)
        change f (GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin 2) x)) = 1
        rw [GeneralLinearGroup.det_scalar, Fintype.card_fin, map_pow, he]
      have hsur : Function.Surjective (ProjGenLinGroup.lift F hk) := by
        intro z
        obtain ⟨a, ha⟩ := extra hd f hf z
        exact ⟨ProjGenLinGroup.mk a, ha⟩
      have hr := Group.rank_le_of_surjective _ (QuotientGroup.mk'_surjective (powSubgroup 2 m))
      refine (Nat.add_le_add (hr.trans hu) (le_refl 1)).trans (lower _ hsur
        (fun z => Prod.ext (he z.1) (bit_square z.2)) ?_)
      rw [Nat.card_prod, hc, bit_card, pow_succ]
  · rw [add_zero]
    let q := QuotientGroup.mk' (powSubgroup n m)
    let F := (q.comp GeneralLinearGroup.det : GLnm n m →* _)
    have hk : F.comp (GeneralLinearGroup.scalar (Fin n)) = 1 := by
      apply MonoidHom.ext
      intro x
      change q (GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin n) x)) = 1
      rw [GeneralLinearGroup.det_scalar, Fintype.card_fin]
      exact (QuotientGroup.eq_one_iff (x ^ n)).mpr ⟨x,rfl⟩
    apply Group.rank_le_of_surjective (ProjGenLinGroup.lift F hk)
    intro z
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (powSubgroup n m) z
    obtain ⟨a, rfl⟩ := GeneralLinearGroup.det_surjective (n := Fin n) x
    exact ⟨ProjGenLinGroup.mk a, rfl⟩
