-- Prove2me | solution 1 for DepthOneCSS.tess_basis
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:44:11.024891+00:00
-- url     : https://prove2.me/submissions/d559599a-b372-4714-9d17-50d4224db45a

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_50.hex_f7.Def_DepthOneCSS_Tesseract

set_option autoImplicit false

open Finset Matrix Complex

open DepthOneCSS

set_option linter.unusedSectionVars false


namespace P2M_a723c848

section Gen
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by revert z; decide

lemma mem_perp (Y : Submodule (ZMod 2) (BVec ι)) (v : BVec ι) :
    v ∈ perp Y ↔ ∀ y ∈ Y, y ⬝ᵥ v = 0 := Iff.rfl

lemma supp_ind (S : Finset ι) : supp (ind S) = S := by
  ext x; simp [supp, ind]

lemma wt_ind (S : Finset ι) : wt (ind S) = S.card := by rw [wt, supp_ind]

lemma ind_supp (v : BVec ι) : ind (supp v) = v := by
  funext x
  rcases zmod2_cases (v x) with h | h <;> simp [ind, supp, h]

lemma eq_zero_of_supp (v : BVec ι) (h : supp v = ∅) : v = 0 := by
  rw [← ind_supp v, h]; funext x; simp [ind]

lemma sum_ind_mul (S : Finset ι) (f : ι → ZMod 2) : ∑ x, ind S x * f x = ∑ x ∈ S, f x := by
  simp [ind, ite_mul, Finset.sum_ite_mem]

lemma sum_mul_ind (S : Finset ι) (f : ι → ZMod 2) : ∑ x, f x * ind S x = ∑ x ∈ S, f x := by
  simp [ind, mul_ite, Finset.sum_ite_mem]

lemma sum_eq_card (v : BVec ι) : ∑ x, v x = ((supp v).card : ZMod 2) := by
  conv_lhs => rw [← ind_supp v]
  simp [ind, Finset.sum_ite_mem]

end Gen

section Aff

abbrev V (n : ℕ) := Fin n → ZMod 2

lemma zadd_self (z : ZMod 2) : z + z = 0 := by revert z; decide

lemma vadd_self {n : ℕ} (a : V n) : a + a = 0 := funext fun i => zadd_self (a i)

lemma veq_of_add_eq_zero {n : ℕ} {a b : V n} (h : a + b = 0) : a = b := by
  have := congrArg (· + b) h
  simp only [add_assoc, vadd_self, add_zero, zero_add] at this
  exact this

def affFun {n : ℕ} (c0 : ZMod 2) (c : Fin n → ZMod 2) : BVec (V n) :=
  fun x => c0 + ∑ i, c i * x i

def affMap (n : ℕ) : (ZMod 2 × (Fin n → ZMod 2)) →ₗ[ZMod 2] BVec (V n) where
  toFun p := affFun p.1 p.2
  map_add' p q := by
    funext x
    simp only [affFun, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' a p := by
    funext x
    simp only [affFun, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum, mul_add, mul_assoc]

lemma affMap_apply {n : ℕ} (p : ZMod 2 × (Fin n → ZMod 2)) (x : V n) :
    affMap n p x = p.1 + ∑ i, p.2 i * x i := rfl

lemma mem_perp_aff {n : ℕ} (w : BVec (V n)) :
    w ∈ perp (LinearMap.range (affMap n)) ↔ (∑ x, w x = 0) ∧ ∀ i, ∑ x, x i * w x = 0 := by
  rw [mem_perp]
  constructor
  · intro h
    refine ⟨?_, fun i => ?_⟩
    · have := h (affMap n (1, 0)) ⟨_, rfl⟩
      simpa [affMap_apply, dotProduct] using this
    · have := h (affMap n (0, Pi.single i 1)) ⟨_, rfl⟩
      simpa [affMap_apply, dotProduct, Pi.single_apply] using this
  · rintro ⟨h1, h2⟩ y ⟨p, rfl⟩
    show ∑ x, (p.1 + ∑ i, p.2 i * x i) * w x = 0
    simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    rw [← Finset.mul_sum, h1, mul_zero, zero_add, Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    simp only [mul_assoc]
    rw [← Finset.mul_sum, h2 i, mul_zero]

lemma perp_aff_props {n : ℕ} (w : BVec (V n)) (hw : w ∈ perp (LinearMap.range (affMap n))) :
    ((supp w).card : ZMod 2) = 0 ∧ (supp w).sum id = 0 := by
  rw [mem_perp_aff] at hw
  obtain ⟨h1, h2⟩ := hw
  refine ⟨by rw [← sum_eq_card]; exact h1, ?_⟩
  funext i
  rw [Finset.sum_apply]
  simp only [id, Pi.zero_apply]
  rw [← h2 i]
  conv_rhs => rw [← ind_supp w]
  rw [sum_mul_ind]

lemma perp_aff_wt {n : ℕ} (w : BVec (V n)) (hw : w ∈ perp (LinearMap.range (affMap n)))
    (h0 : w ≠ 0) : 4 ≤ wt w := by
  obtain ⟨hc, hs⟩ := perp_aff_props w hw
  unfold wt
  by_contra hlt
  push Not at hlt
  have hne : supp w ≠ ∅ := fun h => h0 (eq_zero_of_supp w h)
  generalize hS : supp w = S at hc hs hne hlt
  interval_cases hk : S.card
  · exact hne (Finset.card_eq_zero.mp hk)
  · simp at hc
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hk
    rw [Finset.sum_pair hab] at hs
    exact hab (veq_of_add_eq_zero hs)
  · exact absurd hc (by decide)

end Aff

section Tess

lemma affMap_decomp {n : ℕ} (p : ZMod 2 × (Fin n → ZMod 2)) :
    affMap n p = p.1 • affMap n (1, 0) + ∑ i, p.2 i • affMap n (0, Pi.single i 1) := by
  funext x
  simp [affMap_apply, Finset.sum_apply, Pi.single_apply]

lemma ind_coord {n : ℕ} (i : Fin n) :
    ind (univ.filter fun x : V n => x i = 1) = affMap n (0, Pi.single i 1) := by
  funext x
  rw [affMap_apply]
  simp only [ind, mem_filter, mem_univ, true_and, Pi.single_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', zero_add]
  rcases zmod2_cases (x i) with h | h <;> simp [h]

lemma ind_even : ind (univ.filter fun x : TVert => ∑ i, x i = 0) = affMap 4 (1, fun _ => 1) := by
  funext x
  rw [affMap_apply]
  simp only [ind, mem_filter, mem_univ, true_and, one_mul]
  generalize ∑ i, x i = s
  rcases zmod2_cases s with h | h <;> simp [h]; decide

lemma tess_SX_eq : tesseract.SX = LinearMap.range (affMap 4) := by
  apply le_antisymm
  · show Submodule.span (ZMod 2) _ ≤ _
    rw [Submodule.span_le]
    intro v hv
    simp only [Set.mem_setOf_eq, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.mem_singleton] at hv
    rcases hv with ⟨i, rfl⟩ | rfl
    · rw [ind_coord]; exact ⟨_, rfl⟩
    · rw [ind_even]; exact ⟨_, rfl⟩
  · have hc : ∀ i : Fin 4, affMap 4 (0, Pi.single i 1) ∈ tesseract.SX := by
      intro i
      rw [← ind_coord]
      apply Submodule.subset_span
      simp
    have he : affMap 4 (1, fun _ => 1) ∈ tesseract.SX := by
      rw [← ind_even]
      apply Submodule.subset_span
      simp
    have h1 : affMap 4 (1, 0) ∈ tesseract.SX := by
      have : affMap 4 (1, 0) = affMap 4 (1, fun _ => 1) - ∑ i, affMap 4 (0, Pi.single i 1) := by
        rw [affMap_decomp (1, fun _ => 1)]
        simp
      rw [this]
      exact sub_mem he (sum_mem fun i _ => hc i)
    rintro v ⟨p, rfl⟩
    rw [affMap_decomp]
    exact add_mem (Submodule.smul_mem _ _ h1) (sum_mem fun i _ => Submodule.smul_mem _ _ (hc i))

lemma tess_SZ_eq : tesseract.SZ = LinearMap.range (affMap 4) := tess_SX_eq

lemma affMap_injective (n : ℕ) : Function.Injective (affMap n) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro p hp
  have h0 : p.1 = 0 := by
    have := congrFun hp 0
    simpa [affMap_apply] using this
  have h1 : ∀ i, p.2 i = 0 := by
    intro i
    have := congrFun hp (Pi.single i 1)
    simpa [affMap_apply, h0, Pi.single_apply] using this
  ext
  · exact h0
  · exact h1 _

lemma finrank_aff (n : ℕ) : Module.finrank (ZMod 2) (LinearMap.range (affMap n)) = n + 1 := by
  rw [LinearMap.finrank_range_of_inj (affMap_injective n)]
  simp [Module.finrank_prod]
  ring

lemma aff4_selforth : ∀ p : ZMod 2 × (Fin 4 → ZMod 2),
    (∑ x : TVert, affMap 4 p x = 0) ∧ ∀ i, ∑ x : TVert, x i * affMap 4 p x = 0 := by
  simp only [affMap_apply, Fin.sum_univ_four]
  decide

lemma aff4_wt : ∀ p : ZMod 2 × (Fin 4 → ZMod 2), wt (affMap 4 p) ≠ 4 := by
  simp only [wt, supp, affMap_apply, Fin.sum_univ_four]
  decide

lemma finrank_bvec {ι : Type*} [Fintype ι] : Module.finrank (ZMod 2) (BVec ι) = Fintype.card ι :=
  Module.finrank_fintype_fun_eq_card (ZMod 2)

lemma dot_nondeg {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (dotProductBilin (ZMod 2) (ZMod 2) : LinearMap.BilinForm (ZMod 2) (BVec ι)).Nondegenerate := by
  constructor
  · intro m hm
    funext i
    have := hm (Pi.single i 1)
    simpa [dotProduct, Pi.single_apply] using this
  · intro m hm
    funext i
    have := hm (Pi.single i 1)
    simpa [dotProduct, Pi.single_apply] using this

lemma finrank_perp {ι : Type*} [Fintype ι] [DecidableEq ι] (Y : Submodule (ZMod 2) (BVec ι)) :
    Module.finrank (ZMod 2) (perp Y) = Fintype.card ι - Module.finrank (ZMod 2) Y := by
  unfold perp
  rw [LinearMap.BilinForm.finrank_orthogonal dot_nondeg, finrank_bvec]

abbrev RM14 : Submodule (ZMod 2) (BVec TVert) := LinearMap.range (affMap 4)

lemma tess_LX (v : BVec TVert) : v ∈ tesseract.LX ↔ v ∈ perp RM14 ∧ v ∉ RM14 := by
  show v ∈ perp tesseract.SZ ∧ v ∉ tesseract.SX ↔ _
  rw [tess_SX_eq, tess_SZ_eq]

lemma tess_LZ (v : BVec TVert) : v ∈ tesseract.LZ ↔ v ∈ perp RM14 ∧ v ∉ RM14 := by
  show v ∈ perp tesseract.SX ∧ v ∉ tesseract.SZ ↔ _
  rw [tess_SX_eq, tess_SZ_eq]

lemma LX_wt (v : BVec TVert) (hv : v ∈ perp RM14 ∧ v ∉ RM14) : 4 ≤ wt v :=
  perp_aff_wt v hv.1 (fun h => hv.2 (h ▸ Submodule.zero_mem _))

lemma isPlane_iff (P : Finset TVert) : IsPlane P ↔ P.card = 4 ∧ P.sum id = 0 := by
  constructor
  · rintro ⟨x, u, v, hu, hv, huv, rfl⟩
    have huv' : u + v ≠ 0 := fun h => huv (veq_of_add_eq_zero h)
    have key : ∀ a b : TVert, a ≠ b → x + a ≠ x + b := fun a b h e => h (add_left_cancel e)
    have huuv : u ≠ u + v := by
      intro h
      apply hv
      have := congrArg (u + ·) h
      simpa [← add_assoc, vadd_self] using this.symm
    have hvuv : v ≠ u + v := by
      intro h
      apply hu
      have := congrArg (· + v) h
      simpa [add_assoc, vadd_self] using this.symm
    have n3 : x + v ≠ x + u + v := by rw [add_assoc]; exact key _ _ hvuv
    have n2 : x + u ∉ ({x + v, x + u + v} : Finset TVert) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      rw [add_assoc]
      exact ⟨key _ _ huv, key _ _ huuv⟩
    have nz : ∀ b : TVert, b ≠ 0 → x ≠ x + b :=
      fun b h e => h (add_left_cancel (e.symm.trans (add_zero x).symm))
    have n1 : x ∉ ({x + u, x + v, x + u + v} : Finset TVert) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      rw [add_assoc]
      exact ⟨nz _ hu, nz _ hv, nz _ huv'⟩
    refine ⟨?_, ?_⟩
    · rw [Finset.card_insert_of_notMem n1, Finset.card_insert_of_notMem n2, Finset.card_pair n3]
    · rw [Finset.sum_insert n1, Finset.sum_insert n2, Finset.sum_pair n3]
      simp only [id]
      have : x + (x + u + (x + v + (x + u + v))) = (x + x) + (x + x) + (u + u) + (v + v) := by
        abel
      rw [this]
      simp [vadd_self]
  · rintro ⟨hc, hs⟩
    obtain ⟨a, t, hat, rfl, ht⟩ := Finset.card_eq_succ.mp hc
    obtain ⟨b, c, d, hbc, hbd, hcd, rfl⟩ := Finset.card_eq_three.mp ht
    have hat' := hat
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hat'
    obtain ⟨hab, hac, had⟩ := hat'
    have hb' : b ∉ ({c, d} : Finset TVert) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hbc, hbd⟩
    rw [Finset.sum_insert hat, Finset.sum_insert hb', Finset.sum_pair hcd] at hs
    simp only [id] at hs
    have hd : d = a + b + c := by
      apply veq_of_add_eq_zero
      have : d + (a + b + c) = a + (b + (c + d)) := by abel
      rw [this, hs]
    refine ⟨a, a + b, a + c, ?_, ?_, ?_, ?_⟩
    · intro h; exact hab (veq_of_add_eq_zero h)
    · intro h; exact hac (veq_of_add_eq_zero h)
    · intro h; exact hbc (add_left_cancel h)
    · have e1 : a + (a + b) = b := by rw [← add_assoc, vadd_self, zero_add]
      have e2 : a + (a + c) = c := by rw [← add_assoc, vadd_self, zero_add]
      have e3 : b + (a + c) = d := by rw [hd]; abel
      rw [e1, e2, e3]

lemma plane_mem (P : Finset TVert) (hP : IsPlane P) : ind P ∈ perp RM14 ∧ ind P ∉ RM14 := by
  rw [isPlane_iff] at hP
  constructor
  · rw [mem_perp_aff]
    constructor
    · rw [sum_eq_card, supp_ind, hP.1]; decide
    · intro i
      rw [sum_mul_ind]
      have := congrFun hP.2 i
      rw [Finset.sum_apply] at this
      simpa using this
  · rintro ⟨p, hp⟩
    apply aff4_wt p
    rw [hp, wt_ind, hP.1]

lemma P0_plane : IsPlane (univ.filter fun x : TVert => x 0 = 0 ∧ x 1 = 0) := by
  rw [isPlane_iff]; decide

lemma P0_card : (univ.filter fun x : TVert => x 0 = 0 ∧ x 1 = 0).card = 4 := by decide

lemma tess_dX : tesseract.dX = 4 := by
  apply le_antisymm
  · have hm := plane_mem _ P0_plane
    calc tesseract.dX ≤ (wt (ind (univ.filter fun x : TVert => x 0 = 0 ∧ x 1 = 0)) : ℕ∞) :=
          iInf₂_le _ ((tess_LX _).mpr hm)
      _ = 4 := by rw [wt_ind, P0_card]; rfl
  · apply le_iInf₂
    intro v hv
    exact_mod_cast LX_wt v ((tess_LX v).mp hv)

lemma tess_dZ : tesseract.dZ = 4 := by
  apply le_antisymm
  · have hm := plane_mem _ P0_plane
    calc tesseract.dZ ≤ (wt (ind (univ.filter fun x : TVert => x 0 = 0 ∧ x 1 = 0)) : ℕ∞) :=
          iInf₂_le _ ((tess_LZ _).mpr hm)
      _ = 4 := by rw [wt_ind, P0_card]; rfl
  · apply le_iInf₂
    intro v hv
    exact_mod_cast LX_wt v ((tess_LZ v).mp hv)

lemma tess_dist : tesseract.dist = 4 := by
  rw [CSSCode.dist, tess_dX, tess_dZ, min_self]

lemma tess_valid : tesseract.IsValid := by
  show tesseract.SX ≤ perp tesseract.SZ
  rw [tess_SX_eq, tess_SZ_eq]
  rintro v ⟨p, rfl⟩
  rw [mem_perp_aff]
  exact aff4_selforth p

lemma tess_numLogical : tesseract.numLogical = 6 := by
  unfold CSSCode.numLogical
  rw [finrank_perp, tess_SZ_eq, tess_SX_eq, finrank_aff]
  simp

lemma planes_eq : {P : Finset TVert | IsPlane P} =
    ↑((powersetCard 4 (univ : Finset TVert)).filter (fun P => P.sum id = 0)) := by
  ext P
  simp only [Set.mem_setOf_eq, coe_filter, mem_powersetCard, subset_univ, true_and, isPlane_iff]

lemma planes_card_fs :
    ((powersetCard 4 (univ : Finset TVert)).filter (fun P => P.sum id = 0)).card = 140 := by
  decide +kernel

def sqFn (t : Fin 4 × Fin 4 × ZMod 2 × ZMod 2) : Finset TVert :=
  univ.filter fun x => x t.1 = t.2.2.1 ∧ x t.2.1 = t.2.2.2

def sqIdx : Finset (Fin 4 × Fin 4 × ZMod 2 × ZMod 2) := univ.filter fun t => t.1 < t.2.1

lemma squares_card_fs : (sqIdx.image sqFn).card = 24 := by
  unfold sqIdx sqFn
  decide +kernel

lemma squares_eq : {P : Finset TVert | DepthOneCSS.IsSquare P} = ↑(sqIdx.image sqFn) := by
  ext P
  simp only [Set.mem_setOf_eq, coe_image, Set.mem_image, mem_coe, sqIdx, mem_filter, mem_univ,
    true_and, DepthOneCSS.IsSquare, sqFn]
  constructor
  · rintro ⟨i, j, hij, a, b, rfl⟩
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨(i, j, a, b), h, rfl⟩
    · refine ⟨(j, i, b, a), h, ?_⟩
      ext x
      simp [and_comm]
  · rintro ⟨⟨i, j, a, b⟩, h, rfl⟩
    exact ⟨i, j, ne_of_lt h, a, b, rfl⟩

lemma sq_props : ∀ i j : Fin 4, i ≠ j → ∀ a b : ZMod 2,
    (univ.filter fun x : TVert => x i = a ∧ x j = b).card = 4 ∧
    (univ.filter fun x : TVert => x i = a ∧ x j = b).sum id = 0 := by
  decide

lemma square_plane (P : Finset TVert) (hP : DepthOneCSS.IsSquare P) : IsPlane P := by
  obtain ⟨i, j, hij, a, b, rfl⟩ := hP
  rw [isPlane_iff]
  exact sq_props i j hij a b

lemma xbar_sq : ∀ I : TPair,
    DepthOneCSS.IsSquare (univ.filter fun x : TVert => ∀ i ∈ I.1, x i = 0) := by
  unfold DepthOneCSS.IsSquare
  decide +kernel

lemma zbar_sq : ∀ I : TPair,
    DepthOneCSS.IsSquare (univ.filter fun x : TVert => ∀ j, j ∉ I.1 → x j = 0) := by
  unfold DepthOneCSS.IsSquare
  decide +kernel

lemma dot_facts : ∀ I J : TPair, tessXbar I ⬝ᵥ tessZbar J = 1 ↔ I = J := by
  unfold tessXbar tessZbar ind dotProduct
  decide +kernel

lemma supp_sub_left {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : BVec ι) :
    supp a ⊆ pauliSupp a b := by
  intro i hi
  simp only [supp, pauliSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact Or.inl hi

lemma supp_sub_right {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : BVec ι) :
    supp b ⊆ pauliSupp a b := by
  intro i hi
  simp only [supp, pauliSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact Or.inr hi

lemma wt4_plane (a b : BVec TVert) (h : tesseract.IsNontrivialLogical a b)
    (hc : (pauliSupp a b).card = 4) : IsPlane (pauliSupp a b) := by
  obtain ⟨ha, hb, hn⟩ := h
  rw [tess_SZ_eq] at ha
  rw [tess_SX_eq] at hb
  rw [tess_SX_eq, tess_SZ_eq] at hn
  rw [isPlane_iff]
  by_cases haX : a ∈ RM14
  · have hbZ : b ∉ RM14 := fun h => hn ⟨haX, h⟩
    have hw := LX_wt b ⟨hb, hbZ⟩
    have heq : supp b = pauliSupp a b :=
      Finset.eq_of_subset_of_card_le (supp_sub_right a b) (by rw [hc]; exact hw)
    rw [← heq]
    exact ⟨by rw [heq, hc], (perp_aff_props b hb).2⟩
  · have hw := LX_wt a ⟨ha, haX⟩
    have heq : supp a = pauliSupp a b :=
      Finset.eq_of_subset_of_card_le (supp_sub_left a b) (by rw [hc]; exact hw)
    rw [← heq]
    exact ⟨by rw [heq, hc], (perp_aff_props a ha).2⟩

end Tess

end P2M_a723c848

open P2M_a723c848 in
theorem solution :
    tesseract.IsValid ∧ tesseract.numLogical = 6 ∧ tesseract.dist = 4 ∧
    (∀ a b : BVec TVert, tesseract.IsNontrivialLogical a b → (pauliSupp a b).card = 4 →
      IsPlane (pauliSupp a b)) ∧
    (∀ P, IsPlane P → ind P ∈ tesseract.LX ∧ ind P ∈ tesseract.LZ) ∧
    {P : Finset TVert | IsPlane P}.ncard = 140 ∧
    {P : Finset TVert | IsSquare P}.ncard = 24 ∧ (∀ P, IsSquare P → IsPlane P) ∧
    (∀ I : TPair, tessXbar I ∈ tesseract.LX ∧ tessZbar I ∈ tesseract.LZ ∧
      IsSquare (supp (tessXbar I)) ∧ IsSquare (supp (tessZbar I))) ∧
    (∀ I J : TPair, tessXbar I ⬝ᵥ tessZbar J = 1 ↔ I = J) := by
  refine ⟨tess_valid, tess_numLogical, tess_dist, wt4_plane, ?_, ?_, ?_, square_plane, ?_,
    dot_facts⟩
  · intro P hP
    have hm := plane_mem P hP
    exact ⟨(tess_LX _).mpr hm, (tess_LZ _).mpr hm⟩
  · rw [planes_eq, Set.ncard_coe_finset, planes_card_fs]
  · rw [squares_eq, Set.ncard_coe_finset, squares_card_fs]
  · intro I
    have hX : tessXbar I = ind (univ.filter fun x : TVert => ∀ i ∈ I.1, x i = 0) := rfl
    have hZ : tessZbar I = ind (univ.filter fun x : TVert => ∀ j, j ∉ I.1 → x j = 0) := rfl
    have mX := plane_mem _ (square_plane _ (xbar_sq I))
    have mZ := plane_mem _ (square_plane _ (zbar_sq I))
    rw [hX, hZ, supp_ind, supp_ind]
    exact ⟨(tess_LX _).mpr mX, (tess_LZ _).mpr mZ, xbar_sq I, zbar_sq I⟩
