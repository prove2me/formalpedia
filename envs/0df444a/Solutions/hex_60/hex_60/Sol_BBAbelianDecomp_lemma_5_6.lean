-- Prove2me | solution 1 for BBAbelianDecomp.lemma_5_6
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:19:33.62707+00:00
-- url     : https://prove2.me/submissions/a3ee18de-54e5-453d-ace5-c3802f41b181

import Mathlib
import Definitions.hex_30.hex_d1.Def_BBAbelianDecomp_Extension

open BBAbelianDecomp

namespace P2M_6060a899

open BBAbelianDecomp

lemma pairT_add_right {ι : Type*} [Fintype ι] (v : ι → UnitAddCircle) (t t' : ι → ℤ) :
    pairT v (t + t') = pairT v t + pairT v t' := by
  simp [pairT, add_smul, Finset.sum_add_distrib]

lemma pairT_neg_right {ι : Type*} [Fintype ι] (v : ι → UnitAddCircle) (t : ι → ℤ) :
    pairT v (-t) = -pairT v t := by
  simp [pairT, neg_smul, Finset.sum_neg_distrib]

lemma pairT_zero_right {ι : Type*} [Fintype ι] (v : ι → UnitAddCircle) :
    pairT v (0 : ι → ℤ) = 0 := by
  simp [pairT]

lemma torsion_eq_toAddCircle {n : ℕ} [NeZero n] (θ : UnitAddCircle) (h : n • θ = 0) :
    ∃ j : ZMod n, ZMod.toAddCircle j = θ := by
  induction θ using QuotientAddGroup.induction_on with
  | H r =>
    rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at h
    obtain ⟨k, hk⟩ := h
    refine ⟨(k : ZMod n), ?_⟩
    rw [ZMod.toAddCircle_intCast]
    congr 1
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    rw [zsmul_eq_mul, mul_one, nsmul_eq_mul] at hk
    rw [hk]
    field_simp

/-- circle-valued homomorphisms are the circle-valued characters -/
noncomputable def homEquivAddChar (Q : Type*) [AddCommGroup Q] :
    (Q →+ UnitAddCircle) ≃ AddChar Q Circle where
  toFun ψ :=
    { toFun := fun q => AddCircle.toCircle (ψ q)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun a b => by simp [AddCircle.toCircle_add] }
  invFun χ :=
    { toFun := fun q => (AddCircle.homeomorphCircle (T := 1) one_ne_zero).symm (χ q)
      map_zero' := by
        apply (AddCircle.homeomorphCircle (T := 1) one_ne_zero).injective
        simp [AddCircle.homeomorphCircle_apply]
      map_add' := fun a b => by
        apply (AddCircle.homeomorphCircle (T := 1) one_ne_zero).injective
        rw [Homeomorph.apply_symm_apply, AddCircle.homeomorphCircle_apply,
          AddCircle.toCircle_add, ← AddCircle.homeomorphCircle_apply one_ne_zero,
          ← AddCircle.homeomorphCircle_apply one_ne_zero, Homeomorph.apply_symm_apply,
          Homeomorph.apply_symm_apply, AddChar.map_add_eq_mul] }
  left_inv ψ := by
    ext q
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddChar.coe_mk]
    rw [← AddCircle.homeomorphCircle_apply one_ne_zero, Homeomorph.symm_apply_apply]
  right_inv χ := by
    ext q
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddChar.coe_mk]
    rw [← AddCircle.homeomorphCircle_apply one_ne_zero, Homeomorph.apply_symm_apply]

lemma card_hom_circle (Q : Type*) [AddCommGroup Q] [Finite Q] :
    Nat.card (Q →+ UnitAddCircle) = Nat.card Q := by
  classical
  have := Fintype.ofFinite Q
  rw [Nat.card_congr ((homEquivAddChar Q).trans AddChar.circleEquivComplex.toEquiv)]
  have := AddChar.card_eq (α := Q)
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at this
  exact this

/-- the standard pairing character -/
noncomputable def kap {s : ℕ} (M : Fin s → ℕ) [∀ i, NeZero (M i)]
    (ξ : (i : Fin s) → ZMod (M i)) : ((i : Fin s) → ZMod (M i)) →+ UnitAddCircle where
  toFun x := ∑ i, ZMod.toAddCircle (ξ i * x i)
  map_zero' := by simp
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]

lemma kap_apply {s : ℕ} (M : Fin s → ℕ) [∀ i, NeZero (M i)]
    (ξ x : (i : Fin s) → ZMod (M i)) : kap M ξ x = ∑ i, ZMod.toAddCircle (ξ i * x i) := rfl

lemma kap_add_left {s : ℕ} (M : Fin s → ℕ) [∀ i, NeZero (M i)]
    (ξ ξ' x : (i : Fin s) → ZMod (M i)) : kap M (ξ + ξ') x = kap M ξ x + kap M ξ' x := by
  simp [kap_apply, add_mul, Finset.sum_add_distrib]

lemma kap_sub_left {s : ℕ} (M : Fin s → ℕ) [∀ i, NeZero (M i)]
    (ξ ξ' x : (i : Fin s) → ZMod (M i)) : kap M (ξ - ξ') x = kap M ξ x - kap M ξ' x := by
  simp [kap_apply, sub_mul, Finset.sum_sub_distrib]

lemma kap_single {s : ℕ} (M : Fin s → ℕ) [∀ i, NeZero (M i)]
    (ξ : (i : Fin s) → ZMod (M i)) (i : Fin s) (a : ZMod (M i)) :
    kap M ξ (Pi.single i a) = ZMod.toAddCircle (ξ i * a) := by
  rw [kap_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma kap_bijective {s : ℕ} (M : Fin s → ℕ) [∀ i, NeZero (M i)] :
    Function.Bijective (kap M) := by
  constructor
  · intro ξ ξ' h
    funext i
    have := DFunLike.congr_fun h (Pi.single i 1)
    rw [kap_single, kap_single, mul_one, mul_one] at this
    exact ZMod.toAddCircle_injective _ this
  · intro φ
    have htor : ∀ i, (M i) • φ (Pi.single i 1) = 0 := by
      intro i
      rw [← map_nsmul, ← Pi.single_smul, nsmul_eq_mul, mul_one, ZMod.natCast_self,
        Pi.single_zero, map_zero]
    choose ξ hξ using fun i => torsion_eq_toAddCircle (φ (Pi.single i 1)) (htor i)
    refine ⟨ξ, ?_⟩
    refine AddMonoidHom.functions_ext _ _ _ fun i a => ?_
    rw [kap_single]
    have ha : a = a.val • (1 : ZMod (M i)) := by
      rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    conv_rhs => rw [ha, Pi.single_smul, map_nsmul]
    rw [← hξ i, ← map_nsmul]
    congr 1
    rw [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]

variable {G : Type*} [AddCommGroup G]

lemma exists_ext (S : ExtSetup G) (v : S.Idx → UnitAddCircle) (hv : v ∈ dualClasses S.L) :
    ∃ ψ : G →+ UnitAddCircle, ∀ t, ψ (S.Phi t) = pairT v t := by
  let pv : (S.Idx → ℤ) →+ UnitAddCircle :=
    { toFun := fun t => pairT v t
      map_zero' := by simp [pairT]
      map_add' := fun a b => pairT_add_right v a b }
  have hker : S.Phi.ker ≤ pv.ker := fun t ht => hv t ht
  obtain ⟨ψ, hψ⟩ := (Module.Baer.of_divisible UnitAddCircle).extension_property_addMonoidHom
    (QuotientAddGroup.kerLift S.Phi) (QuotientAddGroup.kerLift_injective _)
    (QuotientAddGroup.lift S.Phi.ker pv hker)
  refine ⟨ψ, fun t => ?_⟩
  have := DFunLike.congr_fun hψ (QuotientAddGroup.mk t)
  simpa [pv] using this

/-- coordinates of `H^+` -/
def eps (S : ExtSetup G) (x : S.CycPlus) : G := ∑ i, (x i).val • S.y' i

lemma eps_add (S : ExtSetup G) (hS : S.Valid) (x x' : S.CycPlus) :
    eps S (x + x') = eps S x + eps S x' := by
  have : ∀ i, NeZero (S.M i) := fun i => ⟨by have := (hS.2.1 i).1; omega⟩
  simp only [eps, ← Finset.sum_add_distrib, ← add_nsmul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have key : ∀ n : ℕ, (n % S.M i) • S.y' i = n • S.y' i := by
    intro n
    have h := (hS.2.1 i).2
    rw [← h]
    exact mod_addOrderOf_nsmul _ _
  rw [Pi.add_apply, ZMod.val_add, key]

noncomputable def epsHom (S : ExtSetup G) (hS : S.Valid) : S.CycPlus →+ G :=
  AddMonoidHom.mk' (eps S) (eps_add S hS)

lemma epsHom_apply (S : ExtSetup G) (hS : S.Valid) (x : S.CycPlus) :
    epsHom S hS x = eps S x := rfl

lemma eps_injective (S : ExtSetup G) (hS : S.Valid) : Function.Injective (eps S) := by
  have : ∀ i, NeZero (S.M i) := fun i => ⟨by have := (hS.2.1 i).1; omega⟩
  intro x x' h
  let f : S.CycPlus → ((i : Fin S.r) → Fin (S.N i)) × ((i : Fin S.s) → Fin (S.M i)) :=
    fun x => (fun i => ⟨0, by have := (hS.1 i).1; omega⟩, fun i => ⟨(x i).val, ZMod.val_lt _⟩)
  have hfx : ∀ x, (∑ i, (((f x).1 i : ℕ)) • S.y i + ∑ i, (((f x).2 i : ℕ)) • S.y' i) = eps S x := by
    intro x
    simp [f, eps]
  have := hS.2.2 (a₁ := f x) (a₂ := f x') (by simp only [hfx]; exact h)
  funext i
  have h2 := congrArg (fun p => ((p.2 i : Fin (S.M i)) : ℕ)) this
  simp only [f] at h2
  exact ZMod.val_injective _ h2

lemma eps_intCast (S : ExtSetup G) (hS : S.Valid) (i : Fin S.s) (z : ℤ) :
    ((z : ZMod (S.M i))).val • S.y' i = z • S.y' i := by
  have : NeZero (S.M i) := ⟨by have := (hS.2.1 i).1; omega⟩
  rw [← natCast_zsmul, ZMod.val_intCast]
  have h := (hS.2.1 i).2
  have : (z % (S.M i : ℤ)) • S.y' i = z • S.y' i := by
    rw [← h]
    exact mod_addOrderOf_zsmul _ _
  exact this

lemma charXi_eps (S : ExtSetup G) (hS : S.Valid) [∀ i, NeZero (S.M i)] (ξ x : S.CycPlus) :
    S.charXi ξ (eps S x) = kap S.M ξ x := by
  have hex : ∃ x' : S.CycPlus, ∑ i, (x' i).val • S.y' i = eps S x := ⟨x, rfl⟩
  rw [ExtSetup.charXi, dif_pos hex]
  have hc : hex.choose = x := eps_injective S hS hex.choose_spec
  rw [hc]
  unfold phaseCyc
  rw [kap_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ZMod.toAddCircle_natCast, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

lemma chiV_Phi (S : ExtSetup G) (v : S.Idx → UnitAddCircle) (hv : v ∈ dualClasses S.L)
    (t : S.Idx → ℤ) : S.chiV v (S.Phi t) = pairT v t := by
  have hex : ∃ t', S.Phi t' = S.Phi t := ⟨t, rfl⟩
  rw [ExtSetup.chiV, dif_pos hex]
  have hmem : hex.choose + -t ∈ S.L := by
    show S.Phi (hex.choose + -t) = 0
    rw [map_add, map_neg, hex.choose_spec, add_neg_cancel]
  have h0 := hv _ hmem
  rw [pairT_add_right, pairT_neg_right] at h0
  exact (eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact h0))

/-- the lattice vector whose image under `Φ` is `a_j` -/
def tau (S : ExtSetup G) (j : Fin S.d) : S.Idx → ℤ :=
  Sum.elim (fun j' => if j' = j then 1 else 0) (fun l => -S.β j l)

lemma Phi_tau (S : ExtSetup G) (j : Fin S.d) : S.Phi (tau S j) = S.a j := by
  show ∑ k, tau S j k • S.evalSeq k = S.a j
  rw [Fintype.sum_sum_type]
  simp only [tau, ExtSetup.evalSeq, Sum.elim_inl, Sum.elim_inr, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, neg_smul, Finset.sum_neg_distrib, ExtSetup.h]
  abel

lemma pairT_tau (S : ExtSetup G) (v : S.Idx → UnitAddCircle) (j : Fin S.d) :
    pairT v (tau S j) = v (Sum.inl j) - ∑ l, S.β j l • v (Sum.inr l) := by
  unfold pairT
  rw [Fintype.sum_sum_type]
  simp only [tau, Sum.elim_inl, Sum.elim_inr, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, neg_smul, Finset.sum_neg_distrib]
  abel

/-- the coefficient vectors of `a_j` -/
def alphaV (S : ExtSetup G) (j : Fin S.d) : S.CycPlus := fun i => (S.α j i : ZMod (S.M i))

lemma eps_alphaV (S : ExtSetup G) (hS : S.Valid) (j : Fin S.d) : eps S (alphaV S j) = S.a j := by
  unfold eps alphaV ExtSetup.a
  refine Finset.sum_congr rfl fun i _ => ?_
  exact eps_intCast S hS i _

lemma cong_iff (S : ExtSetup G) [∀ i, NeZero (S.M i)] (v : S.Idx → UnitAddCircle)
    (ξ : S.CycPlus) :
    S.Cong v ξ ↔ ∀ j, kap S.M ξ (alphaV S j) = pairT v (tau S j) := by
  unfold ExtSetup.Cong
  refine forall_congr' fun j => ?_
  rw [pairT_tau, kap_apply]
  have : ∀ i, ((((S.α j i * ((ξ i).val : ℤ) : ℤ) : ℝ) / (S.M i : ℝ) : ℝ) : UnitAddCircle) =
      ZMod.toAddCircle (ξ i * alphaV S j i) := by
    intro i
    rw [← ZMod.toAddCircle_intCast, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val,
      mul_comm]
    rfl
  simp only [this]

end P2M_6060a899

open P2M_6060a899 in
theorem solution (G : Type*) [AddCommGroup G] [Finite G] (S : ExtSetup G) (hS : S.Valid)
    (v : S.Idx → UnitAddCircle) (hv : v ∈ dualClasses S.L) :
    {ξ : S.CycPlus | S.Cong v ξ}.ncard * Nat.card S.Asub = Nat.card S.Hplus ∧
      (∀ ξ : S.CycPlus, S.Cong v ξ ↔ ∀ g ∈ S.Asub, S.charXi ξ g = S.chiV v g) ∧
      (∃ ξ : S.CycPlus, S.Cong v ξ) ∧
      ((∃! ξ : S.CycPlus, S.Cong v ξ) ↔ S.Asub = S.Hplus) := by
  have hM : ∀ i, NeZero (S.M i) := fun i => ⟨by have := (hS.2.1 i).1; omega⟩
  -- (ii)
  have hii : ∀ ξ : S.CycPlus, S.Cong v ξ ↔ ∀ g ∈ S.Asub, S.charXi ξ g = S.chiV v g := by
    intro ξ
    rw [cong_iff]
    constructor
    · intro hC g hg
      have key : ∃ x t, eps S x = g ∧ S.Phi t = g ∧ kap S.M ξ x = pairT v t := by
        induction hg using AddSubgroup.closure_induction with
        | mem g hg =>
          obtain ⟨j, rfl⟩ := hg
          exact ⟨alphaV S j, tau S j, eps_alphaV S hS j, Phi_tau S j, hC j⟩
        | zero =>
          refine ⟨0, 0, ?_, map_zero _, by rw [map_zero, pairT_zero_right]⟩
          rw [← epsHom_apply S hS, map_zero]
        | add g g' _ _ ihg ihg' =>
          obtain ⟨x, t, h1, h2, h3⟩ := ihg
          obtain ⟨x', t', h1', h2', h3'⟩ := ihg'
          refine ⟨x + x', t + t', ?_, ?_, ?_⟩
          · rw [eps_add S hS, h1, h1']
          · rw [map_add, h2, h2']
          · rw [map_add, pairT_add_right, h3, h3']
        | neg g _ ihg =>
          obtain ⟨x, t, h1, h2, h3⟩ := ihg
          refine ⟨-x, -t, ?_, ?_, ?_⟩
          · rw [← epsHom_apply S hS, map_neg, epsHom_apply, h1]
          · rw [map_neg, h2]
          · rw [map_neg, pairT_neg_right, h3]
      obtain ⟨x, t, h1, h2, h3⟩ := key
      have e1 := charXi_eps S hS ξ x
      have e2 := chiV_Phi S v hv t
      rw [h1] at e1
      rw [h2] at e2
      rw [e1, e2, h3]
    · intro h j
      have hmem : S.a j ∈ S.Asub := AddSubgroup.subset_closure ⟨j, rfl⟩
      have := h _ hmem
      rw [← eps_alphaV S hS j, charXi_eps S hS, eps_alphaV S hS j, ← Phi_tau S j,
        chiV_Phi S v hv] at this
      exact this
  -- (iii)
  have hiii : ∃ ξ : S.CycPlus, S.Cong v ξ := by
    obtain ⟨ψ, hψ⟩ := exists_ext S v hv
    have htor : ∀ i, (S.M i) • ψ (S.y' i) = 0 := by
      intro i
      rw [← map_nsmul, ← (hS.2.1 i).2, addOrderOf_nsmul_eq_zero, map_zero]
    choose ξ hξ using fun i => torsion_eq_toAddCircle (ψ (S.y' i)) (htor i)
    have hkap : ∀ x, kap S.M ξ x = ψ (eps S x) := by
      intro x
      rw [kap_apply, eps, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_nsmul, ← hξ i, ← map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]
    refine ⟨ξ, (cong_iff S v ξ).mpr fun j => ?_⟩
    rw [hkap, eps_alphaV S hS j, ← Phi_tau S j, hψ]
  -- counting
  set A' : AddSubgroup S.CycPlus := AddSubgroup.closure (Set.range (alphaV S)) with hA'
  set K0 : Set S.CycPlus := {ξ | ∀ j, kap S.M ξ (alphaV S j) = 0} with hK0
  have hK0card : Nat.card K0 = Nat.card (S.CycPlus ⧸ A') := by
    have e1 : K0 ≃ {φ : S.CycPlus →+ UnitAddCircle // ∀ j, φ (alphaV S j) = 0} :=
      Equiv.subtypeEquiv (Equiv.ofBijective _ (kap_bijective S.M)) (fun ξ => Iff.rfl)
    have e2 : {φ : S.CycPlus →+ UnitAddCircle // ∀ j, φ (alphaV S j) = 0} ≃
        (AddMonoidHom.domRestrictHom A' UnitAddCircle).ker := by
      refine Equiv.subtypeEquivRight fun φ => ?_
      rw [AddMonoidHom.mem_ker, AddMonoidHom.domRestrictHom_apply]
      constructor
      · intro h
        ext ⟨x, hx⟩
        simp only [AddMonoidHom.domRestrict_apply, AddMonoidHom.zero_apply]
        induction hx using AddSubgroup.closure_induction with
        | mem g hg =>
          obtain ⟨j, rfl⟩ := hg
          exact h j
        | zero => exact map_zero _
        | add g g' _ _ ihg ihg' => rw [map_add, ihg, ihg', add_zero]
        | neg g _ ihg => rw [map_neg, ihg, neg_zero]
      · intro h j
        have := DFunLike.congr_fun h ⟨alphaV S j, AddSubgroup.subset_closure ⟨j, rfl⟩⟩
        simpa using this
    rw [Nat.card_congr (e1.trans (e2.trans
      (AddMonoidHom.domRestrictHomKerEquiv UnitAddCircle A').toEquiv))]
    exact card_hom_circle _
  have hcardCyc : Nat.card S.CycPlus = Nat.card (S.CycPlus ⧸ A') * Nat.card A' :=
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup A'
  have hHplus : S.Hplus = (epsHom S hS).range := by
    apply le_antisymm
    · rw [ExtSetup.Hplus, AddSubgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      refine ⟨Pi.single i 1, ?_⟩
      rw [epsHom_apply, eps, Finset.sum_eq_single i]
      · have h2 := (hS.2.1 i).1
        simp only [Pi.single_eq_same]
        rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega), one_smul]
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ i) h
    · rintro _ ⟨x, rfl⟩
      rw [epsHom_apply, eps]
      exact AddSubgroup.sum_mem _ fun i _ =>
        AddSubgroup.nsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self i)) _
  have hAsub : S.Asub = A'.map (epsHom S hS) := by
    rw [ExtSetup.Asub, hA', AddMonoidHom.map_closure, ← Set.range_comp]
    congr 1
    ext g
    simp only [Set.mem_range, Function.comp_apply, epsHom_apply, eps_alphaV S hS]
  have hcardH : Nat.card S.Hplus = Nat.card S.CycPlus := by
    rw [hHplus]
    exact Nat.card_congr (Equiv.ofInjective _ (eps_injective S hS)).symm
  have hcardA : Nat.card S.Asub = Nat.card A' := by
    rw [hAsub]
    exact AddSubgroup.card_map_of_injective (eps_injective S hS)
  -- Sol is a translate of K0
  obtain ⟨ξ₀, hξ₀⟩ := hiii
  have hSol : {ξ : S.CycPlus | S.Cong v ξ} = (fun ζ => ζ + ξ₀) '' K0 := by
    ext ξ
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    rw [cong_iff]
    have h0 := (cong_iff S v ξ₀).mp hξ₀
    constructor
    · intro hC
      refine ⟨ξ - ξ₀, fun j => ?_, by abel⟩
      rw [kap_sub_left, hC j, h0 j, sub_self]
    · rintro ⟨ζ, hζ, rfl⟩ j
      rw [kap_add_left, hζ j, h0 j, zero_add]
  have hSolcard : {ξ : S.CycPlus | S.Cong v ξ}.ncard = Nat.card (S.CycPlus ⧸ A') := by
    rw [hSol, Set.ncard_image_of_injective _ (add_left_injective ξ₀), ← hK0card]
    rfl
  have hi : {ξ : S.CycPlus | S.Cong v ξ}.ncard * Nat.card S.Asub = Nat.card S.Hplus := by
    rw [hSolcard, hcardA, hcardH, hcardCyc]
  refine ⟨hi, hii, ⟨ξ₀, hξ₀⟩, ?_⟩
  -- (iv)
  have hle : S.Asub ≤ S.Hplus := by
    rw [ExtSetup.Asub, AddSubgroup.closure_le]
    rintro _ ⟨j, rfl⟩
    rw [ExtSetup.a]
    exact AddSubgroup.sum_mem _ fun i _ =>
      AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self i)) _
  have hHpos : 0 < Nat.card S.Hplus := Nat.card_pos
  constructor
  · rintro ⟨ξ, hξ, huniq⟩
    have hone : {ξ : S.CycPlus | S.Cong v ξ}.ncard = 1 := by
      rw [Set.ncard_eq_one]
      exact ⟨ξ, Set.ext fun ζ => ⟨fun h => huniq ζ h, fun h => by rw [h]; exact hξ⟩⟩
    rw [hone, one_mul] at hi
    exact AddSubgroup.eq_of_le_of_card_ge hle hi.ge
  · intro hEq
    rw [hEq] at hi
    have hone : {ξ : S.CycPlus | S.Cong v ξ}.ncard = 1 := by
      have := hi
      nlinarith
    obtain ⟨ξ, hξ⟩ := Set.ncard_eq_one.mp hone
    refine ⟨ξ, ?_, ?_⟩
    · have : ξ ∈ {ξ : S.CycPlus | S.Cong v ξ} := by rw [hξ]; rfl
      exact this
    · intro ζ hζ
      have : ζ ∈ {ξ : S.CycPlus | S.Cong v ξ} := hζ
      rw [hξ] at this
      exact this
