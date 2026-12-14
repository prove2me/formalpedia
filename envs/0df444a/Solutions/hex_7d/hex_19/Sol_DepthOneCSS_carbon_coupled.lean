-- Prove2me | solution 1 for DepthOneCSS.carbon_coupled
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T16:51:57.079607+00:00
-- url     : https://prove2.me/submissions/be8e8ebb-30a7-4c13-abbd-b10ba300fa38

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_bf.hex_64.Def_DepthOneCSS_Coupling
import Definitions.hex_b4.hex_b5.Def_DepthOneCSS_Carbon

set_option autoImplicit false

open Finset Matrix Complex

open DepthOneCSS

namespace P2M_7d19e5bb

set_option linter.unusedSectionVars false

lemma zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by revert z; decide

/-! ## General binary linear algebra -/

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma mem_perp (Y : Submodule (ZMod 2) (BVec ι)) (v : BVec ι) :
    v ∈ perp Y ↔ ∀ y ∈ Y, y ⬝ᵥ v = 0 := Iff.rfl

lemma mem_perp_span (S : Set (BVec ι)) (v : BVec ι) :
    v ∈ perp (Submodule.span (ZMod 2) S) ↔ ∀ s ∈ S, s ⬝ᵥ v = 0 := by
  rw [mem_perp]
  constructor
  · intro h s hs; exact h s (Submodule.subset_span hs)
  · intro h y hy
    induction hy using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => simp
    | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
    | smul a x _ hx => rw [smul_dotProduct, hx, smul_zero]

lemma perp_ofFn_iff {n : ℕ} (g : Fin n → BVec ι) (v : BVec ι) :
    v ∈ perp (Submodule.span (ZMod 2) {w | w ∈ List.ofFn g}) ↔ ∀ i, g i ⬝ᵥ v = 0 := by
  rw [mem_perp_span]
  simp [List.mem_ofFn]

lemma not_mem_of_perp {Y : Submodule (ZMod 2) (BVec ι)} {w v : BVec ι} (hw : w ∈ perp Y)
    (h : w ⬝ᵥ v ≠ 0) : v ∉ Y := by
  intro hv
  apply h
  rw [dotProduct_comm]
  exact hw v hv

lemma ind_supp (v : BVec ι) : ind (supp v) = v := by
  funext x; rcases zmod2_cases (v x) with h | h <;> simp [ind, supp, h]

lemma dot_ind (h : BVec ι) (S : Finset ι) : h ⬝ᵥ ind S = ∑ a ∈ S, h a := by
  simp [dotProduct, ind, mul_ite, Finset.sum_ite_mem]

lemma ind_empty : ind (∅ : Finset ι) = 0 := by
  funext x; simp [ind]

lemma wt_le1_zero {m : ℕ} (g : Fin m → BVec ι) (h1 : ∀ a, ∃ j, g j a ≠ 0)
    (v : BVec ι) (hv : ∀ j, g j ⬝ᵥ v = 0) (hw : wt v ≤ 1) : v = 0 := by
  rw [← ind_supp v] at hv ⊢
  unfold wt at hw
  generalize supp v = S at hv hw ⊢
  interval_cases hS : S.card
  · rw [Finset.card_eq_zero.mp hS, ind_empty]
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hS
    obtain ⟨j, hh⟩ := h1 a
    have := hv j
    rw [dot_ind, Finset.sum_singleton] at this
    exact absurd this hh

lemma wt_le3_zero {m : ℕ} (g : Fin m → BVec ι)
    (h1 : ∀ a, ∃ j, g j a ≠ 0)
    (h2 : ∀ a b, a ≠ b → ∃ j, g j a + g j b ≠ 0)
    (h3 : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → ∃ j, g j a + g j b + g j c ≠ 0)
    (v : BVec ι) (hv : ∀ j, g j ⬝ᵥ v = 0) (hw : wt v ≤ 3) : v = 0 := by
  rw [← ind_supp v] at hv ⊢
  unfold wt at hw
  generalize supp v = S at hv hw ⊢
  interval_cases hS : S.card
  · rw [Finset.card_eq_zero.mp hS, ind_empty]
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hS
    obtain ⟨j, hh⟩ := h1 a
    have := hv j
    rw [dot_ind, Finset.sum_singleton] at this
    exact absurd this hh
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hS
    obtain ⟨j, hh⟩ := h2 a b hab
    have := hv j
    rw [dot_ind, Finset.sum_pair hab] at this
    exact absurd this hh
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hS
    obtain ⟨j, hh⟩ := h3 a b c hab hac hbc
    have := hv j
    rw [dot_ind, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, ← add_assoc] at this
    exact absurd this hh

lemma dot_nondeg :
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

lemma finrank_perp (Y : Submodule (ZMod 2) (BVec ι)) :
    Module.finrank (ZMod 2) (perp Y) = Fintype.card ι - Module.finrank (ZMod 2) Y := by
  unfold perp
  rw [LinearMap.BilinForm.finrank_orthogonal dot_nondeg,
    Module.finrank_fintype_fun_eq_card (ZMod 2)]

lemma finrank_span_list {n : ℕ} (g : Fin n → BVec ι)
    (hli : ∀ c : Fin n → ZMod 2, ∑ i, c i • g i = 0 → ∀ i, c i = 0) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {v | v ∈ List.ofFn g}) = n := by
  have hset : {v | v ∈ List.ofFn g} = Set.range g := by
    ext v; simp [List.mem_ofFn]
  rw [hset, finrank_span_eq_card (Fintype.linearIndependent_iff.mpr hli), Fintype.card_fin]

end General

lemma css_ext {ι : Type*} {C D : CSSCode ι} (h1 : C.SX = D.SX) (h2 : C.SZ = D.SZ) : C = D := by
  cases C; cases D; simp only at h1 h2; subst h1; subst h2; rfl

/-! ## Products of spans -/

section Prod

variable {σ κ : Type*} [Fintype σ] [Fintype κ]

def jl : BVec σ →ₗ[ZMod 2] BVec (σ ⊕ κ) where
  toFun a := joinVec a 0
  map_add' a b := by funext j; cases j <;> simp [joinVec]
  map_smul' c a := by funext j; cases j <;> simp [joinVec]

def jr : BVec κ →ₗ[ZMod 2] BVec (σ ⊕ κ) where
  toFun b := joinVec 0 b
  map_add' a b := by funext j; cases j <;> simp [joinVec]
  map_smul' c a := by funext j; cases j <;> simp [joinVec]

lemma mem_prodSub (A : Submodule (ZMod 2) (BVec σ)) (B : Submodule (ZMod 2) (BVec κ))
    (v : BVec (σ ⊕ κ)) :
    v ∈ prodSub A B ↔ (fun i => v (Sum.inl i)) ∈ A ∧ (fun q => v (Sum.inr q)) ∈ B := Iff.rfl

lemma prodSub_span (A : Set (BVec σ)) (B : Set (BVec κ)) :
    prodSub (Submodule.span (ZMod 2) A) (Submodule.span (ZMod 2) B) =
      Submodule.span (ZMod 2) ((jl (κ := κ)) '' A ∪ (jr (σ := σ)) '' B) := by
  apply le_antisymm
  · intro v hv
    rw [mem_prodSub] at hv
    have hv' : v = jl (fun i => v (Sum.inl i)) + jr (fun q => v (Sum.inr q)) := by
      funext j; cases j <;> simp [jl, jr, joinVec]
    rw [hv']
    apply add_mem
    · have h1 : Submodule.map (jl (κ := κ)) (Submodule.span (ZMod 2) A) ≤
          Submodule.span (ZMod 2) ((jl (κ := κ)) '' A ∪ (jr (σ := σ)) '' B) := by
        rw [Submodule.map_span]; exact Submodule.span_mono Set.subset_union_left
      exact h1 (Submodule.mem_map_of_mem hv.1)
    · have h2 : Submodule.map (jr (σ := σ)) (Submodule.span (ZMod 2) B) ≤
          Submodule.span (ZMod 2) ((jl (κ := κ)) '' A ∪ (jr (σ := σ)) '' B) := by
        rw [Submodule.map_span]; exact Submodule.span_mono Set.subset_union_right
      exact h2 (Submodule.mem_map_of_mem hv.2)
  · rw [Submodule.span_le]
    rintro v (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
    · rw [SetLike.mem_coe, mem_prodSub]
      exact ⟨Submodule.subset_span ha, Submodule.zero_mem _⟩
    · rw [SetLike.mem_coe, mem_prodSub]
      exact ⟨Submodule.zero_mem _, Submodule.subset_span hb⟩

end Prod

lemma image_list {α β : Type*} (f : α → β) (l : List α) : f '' {v | v ∈ l} = {v | v ∈ l.map f} := by
  ext v; simp [List.mem_map]

lemma union_list {α : Type*} (l1 l2 : List α) :
    {v | v ∈ l1} ∪ {v | v ∈ l2} = {v | v ∈ l1 ++ l2} := by
  ext v; simp [List.mem_append]

lemma span_list_congr {ι : Type*} {l l' : List (BVec ι)} (h : l = l') :
    Submodule.span (ZMod 2) {v | v ∈ l} = Submodule.span (ZMod 2) {v | v ∈ l'} := by rw [h]

/-! ## The concrete codes -/

def gX : Fin 5 → BVec (Fin 12) :=
  ![lab [1, 3, 5, 7], lab [2, 4, 6, 8], lab [1, 2, 7, 8, 9, 12], lab [1, 2, 5, 6, 10, 12],
    lab [1, 2, 3, 4, 11, 12]]
def gZ : Fin 5 → BVec (Fin 12) :=
  ![lab [1, 6, 7, 8, 10, 12], lab [2, 5, 6, 7, 9, 12], lab [3, 5, 6, 8, 9, 11],
    lab [4, 5, 7, 8, 10, 11], lab [9, 10, 11, 12]]
def hX : Fin 2 → BVec (Fin 8) := ![lab [1, 3, 5, 7], lab [2, 4, 6, 8]]
def hZ : Fin 4 → BVec (Fin 8) :=
  ![lab [1, 6, 7, 8], lab [2, 5, 6, 7], lab [3, 5, 6, 8], lab [4, 5, 7, 8]]
def kXf : Fin 3 → BVec (Fin 4) := ![lab [1, 4], lab [2, 4], lab [3, 4]]
def kZf : Fin 1 → BVec (Fin 4) := ![lab [1, 2, 3, 4]]

lemma carbon_SX : carbon.SX = Submodule.span (ZMod 2) {v | v ∈ List.ofFn gX} := rfl
lemma carbon_SZ : carbon.SZ = Submodule.span (ZMod 2) {v | v ∈ List.ofFn gZ} := rfl
lemma frozen_SX : frozenCube.SX = Submodule.span (ZMod 2) {v | v ∈ List.ofFn hX} := rfl
lemma frozen_SZ : frozenCube.SZ = Submodule.span (ZMod 2) {v | v ∈ List.ofFn hZ} := rfl
lemma kernel_SX : kernel402.SX = Submodule.span (ZMod 2) {v | v ∈ List.ofFn kXf} := rfl
lemma kernel_SZ : kernel402.SZ = Submodule.span (ZMod 2) {v | v ∈ List.ofFn kZf} := rfl

/-! ## (A) The coupled code is the Carbon code -/

lemma listX : (((List.ofFn hX).map (jl (κ := Fin 4)) ++ (List.ofFn kXf).map (jr (σ := Fin 8))).map
    (matE carbonM 0).mulVecLin).map
    (LinearMap.funLeft (ZMod 2) (ZMod 2) finSumFinEquiv.symm) = List.ofFn gX := by
  decide +kernel

lemma listZ : (((List.ofFn hZ).map (jl (κ := Fin 4)) ++ (List.ofFn kZf).map (jr (σ := Fin 8))).map
    (matEinvT carbonM 0).mulVecLin).map
    (LinearMap.funLeft (ZMod 2) (ZMod 2) finSumFinEquiv.symm) = List.ofFn gZ := by
  decide +kernel

lemma coupled_SX :
    ((coupledCode frozenCube kernel402 carbonM 0).reindex finSumFinEquiv).SX = carbon.SX := by
  show Submodule.map _ (Submodule.map _ (prodSub frozenCube.SX kernel402.SX)) = _
  rw [frozen_SX, kernel_SX, prodSub_span, image_list, image_list, union_list, Submodule.map_span,
    image_list, Submodule.map_span, image_list, carbon_SX]
  exact span_list_congr listX

lemma coupled_SZ :
    ((coupledCode frozenCube kernel402 carbonM 0).reindex finSumFinEquiv).SZ = carbon.SZ := by
  show Submodule.map _ (Submodule.map _ (prodSub frozenCube.SZ kernel402.SZ)) = _
  rw [frozen_SZ, kernel_SZ, prodSub_span, image_list, image_list, union_list, Submodule.map_span,
    image_list, Submodule.map_span, image_list, carbon_SZ]
  exact span_list_congr listZ

lemma coupled_eq : (coupledCode frozenCube kernel402 carbonM 0).reindex finSumFinEquiv = carbon :=
  css_ext coupled_SX coupled_SZ

/-! ## (B) The kernel is a stabilizer state -/

lemma kernel_key : ∀ v : BVec (Fin 4), (lab [1, 2, 3, 4] : BVec (Fin 4)) ⬝ᵥ v = 0 →
    v = v 0 • kXf 0 + v 1 • kXf 1 + v 2 • kXf 2 := by
  unfold kXf lab; decide +kernel

lemma kernel_gen_perp : ∀ i : Fin 3, ∀ j : Fin 1, kZf j ⬝ᵥ kXf i = 0 := by
  unfold kXf kZf lab; decide +kernel

lemma mem_span_ofFn {ι : Type*} {n : ℕ} (g : Fin n → BVec ι) (i : Fin n) :
    g i ∈ Submodule.span (ZMod 2) {v | v ∈ List.ofFn g} :=
  Submodule.subset_span (by simp [List.mem_ofFn])

lemma span_ofFn_le {ι : Type*} {n : ℕ} (g : Fin n → BVec ι) (Y : Submodule (ZMod 2) (BVec ι))
    (h : ∀ i, g i ∈ Y) : Submodule.span (ZMod 2) {v | v ∈ List.ofFn g} ≤ Y := by
  rw [Submodule.span_le]
  intro v hv
  simp only [Set.mem_ofPred_eq, List.mem_ofFn] at hv
  obtain ⟨i, rfl⟩ := hv
  exact h i

lemma kernel_stab : kernel402.IsStabilizerState := by
  show kernel402.SX = perp kernel402.SZ
  rw [kernel_SX, kernel_SZ]
  apply le_antisymm
  · apply span_ofFn_le
    intro i
    rw [perp_ofFn_iff]
    exact kernel_gen_perp i
  · intro v hv
    rw [perp_ofFn_iff] at hv
    rw [kernel_key v (hv 0)]
    exact add_mem (add_mem (Submodule.smul_mem _ _ (mem_span_ofFn _ _))
      (Submodule.smul_mem _ _ (mem_span_ofFn _ _))) (Submodule.smul_mem _ _ (mem_span_ofFn _ _))

/-! ## (C) Logical operators -/

lemma tcX0 : toCarbon (frozenXbar 0) = (lab [1, 2, 5, 8] : BVec (Fin 12)) := by
  unfold toCarbon frozenXbar lab; decide +kernel
lemma tcX1 : toCarbon (frozenXbar 1) = (lab [1, 3, 4, 8] : BVec (Fin 12)) := by
  unfold toCarbon frozenXbar lab; decide +kernel
lemma tcZ0 : toCarbon (frozenZbar 0) = (lab [2, 3, 5, 8] : BVec (Fin 12)) := by
  unfold toCarbon frozenZbar lab; decide +kernel
lemma tcZ1 : toCarbon (frozenZbar 1) = (lab [1, 2, 3, 4] : BVec (Fin 12)) := by
  unfold toCarbon frozenZbar lab; decide +kernel

lemma xbar0_perp : ∀ i, gZ i ⬝ᵥ (lab [1, 2, 5, 8] : BVec (Fin 12)) = 0 := by
  unfold gZ lab; decide +kernel
lemma xbar1_perp : ∀ i, gZ i ⬝ᵥ (lab [1, 3, 4, 8] : BVec (Fin 12)) = 0 := by
  unfold gZ lab; decide +kernel
lemma zbar0_perp : ∀ i, gX i ⬝ᵥ (lab [2, 3, 5, 8] : BVec (Fin 12)) = 0 := by
  unfold gX lab; decide +kernel
lemma zbar1_perp : ∀ i, gX i ⬝ᵥ (lab [1, 2, 3, 4] : BVec (Fin 12)) = 0 := by
  unfold gX lab; decide +kernel
lemma pair0 : (lab [2, 3, 5, 8] : BVec (Fin 12)) ⬝ᵥ lab [1, 2, 5, 8] ≠ 0 := by
  unfold lab; decide +kernel
lemma pair1 : (lab [1, 2, 3, 4] : BVec (Fin 12)) ⬝ᵥ lab [1, 3, 4, 8] ≠ 0 := by
  unfold lab; decide +kernel

lemma xbar_mem_perp (j : Fin 2) : toCarbon (frozenXbar j) ∈ perp carbon.SZ := by
  rw [carbon_SZ, perp_ofFn_iff]
  fin_cases j
  · rw [show ((⟨0, by decide⟩ : Fin 2)) = 0 from rfl, tcX0]; exact xbar0_perp
  · rw [show ((⟨1, by decide⟩ : Fin 2)) = 1 from rfl, tcX1]; exact xbar1_perp

lemma zbar_mem_perp (j : Fin 2) : toCarbon (frozenZbar j) ∈ perp carbon.SX := by
  rw [carbon_SX, perp_ofFn_iff]
  fin_cases j
  · rw [show ((⟨0, by decide⟩ : Fin 2)) = 0 from rfl, tcZ0]; exact zbar0_perp
  · rw [show ((⟨1, by decide⟩ : Fin 2)) = 1 from rfl, tcZ1]; exact zbar1_perp

lemma xz_pair (j : Fin 2) : toCarbon (frozenZbar j) ⬝ᵥ toCarbon (frozenXbar j) ≠ 0 := by
  fin_cases j
  · rw [show ((⟨0, by decide⟩ : Fin 2)) = 0 from rfl, tcZ0, tcX0]; exact pair0
  · rw [show ((⟨1, by decide⟩ : Fin 2)) = 1 from rfl, tcZ1, tcX1]; exact pair1

lemma xbar_LX (j : Fin 2) : toCarbon (frozenXbar j) ∈ carbon.LX :=
  ⟨xbar_mem_perp j, not_mem_of_perp (zbar_mem_perp j) (xz_pair j)⟩

lemma zbar_LZ (j : Fin 2) : toCarbon (frozenZbar j) ∈ carbon.LZ := by
  refine ⟨zbar_mem_perp j, not_mem_of_perp (xbar_mem_perp j) ?_⟩
  rw [dotProduct_comm]; exact xz_pair j

/-! ## (D) The image of `Z̄₁` -/

lemma zimage_eq : (fun k => zImage carbonM (frozenZbar 0) (finSumFinEquiv.symm k)) =
    toCarbon (frozenZbar 0) + lab [9, 10, 11, 12] := by
  decide +kernel

/-! ## (E) Distances of the frozen cube -/

lemma hZ_h1 : ∀ a : Fin 8, ∃ j, hZ j a ≠ 0 := by unfold hZ lab; decide +kernel
lemma hZ_h2 : ∀ a b : Fin 8, a ≠ b → ∃ j, hZ j a + hZ j b ≠ 0 := by unfold hZ lab; decide +kernel
lemma hZ_h3 : ∀ a b c : Fin 8, a ≠ b → a ≠ c → b ≠ c → ∃ j, hZ j a + hZ j b + hZ j c ≠ 0 := by
  unfold hZ lab; decide +kernel
lemma hX_h1 : ∀ a : Fin 8, ∃ j, hX j a ≠ 0 := by unfold hX lab; decide +kernel

lemma fz0_perp : ∀ i, hX i ⬝ᵥ (lab [2, 3, 5, 8] : BVec (Fin 8)) = 0 := by
  unfold hX lab; decide +kernel
lemma fx0_perp : ∀ i, hZ i ⬝ᵥ (lab [1, 2, 5, 8] : BVec (Fin 8)) = 0 := by
  unfold hZ lab; decide +kernel
lemma f13_perp : ∀ i, hX i ⬝ᵥ (lab [1, 3] : BVec (Fin 8)) = 0 := by
  unfold hX lab; decide +kernel
lemma fpair0 : (lab [2, 3, 5, 8] : BVec (Fin 8)) ⬝ᵥ lab [1, 2, 5, 8] ≠ 0 := by
  unfold lab; decide +kernel
lemma fpair13 : (lab [1, 2, 5, 8] : BVec (Fin 8)) ⬝ᵥ lab [1, 3] ≠ 0 := by
  unfold lab; decide +kernel

lemma fxbar0 : frozenXbar 0 = (lab [1, 2, 5, 8] : BVec (Fin 8)) := rfl

lemma frozen_xbar_perp : (lab [1, 2, 5, 8] : BVec (Fin 8)) ∈ perp frozenCube.SZ := by
  rw [frozen_SZ, perp_ofFn_iff]; exact fx0_perp

lemma frozen_xbar_LX : (lab [1, 2, 5, 8] : BVec (Fin 8)) ∈ frozenCube.LX := by
  have hz : (lab [2, 3, 5, 8] : BVec (Fin 8)) ∈ perp frozenCube.SX := by
    rw [frozen_SX, perp_ofFn_iff]; exact fz0_perp
  exact ⟨frozen_xbar_perp, not_mem_of_perp hz fpair0⟩

lemma frozen_dX : frozenCube.dX = 4 := by
  apply le_antisymm
  · calc frozenCube.dX ≤ (wt (lab [1, 2, 5, 8] : BVec (Fin 8)) : ℕ∞) := iInf₂_le _ frozen_xbar_LX
      _ = 4 := by
        have : wt (lab [1, 2, 5, 8] : BVec (Fin 8)) = 4 := by unfold wt supp lab; decide +kernel
        rw [this]; rfl
  · apply le_iInf₂
    intro v hv
    obtain ⟨h1, h2⟩ := hv
    have : 4 ≤ wt v := by
      by_contra hlt
      rw [frozen_SZ, perp_ofFn_iff] at h1
      have h0 : v = 0 := wt_le3_zero hZ hZ_h1 hZ_h2 hZ_h3 v h1 (by omega)
      exact h2 (h0 ▸ Submodule.zero_mem _)
    exact_mod_cast this

lemma frozen_w2_LZ : (lab [1, 3] : BVec (Fin 8)) ∈ frozenCube.LZ := by
  refine ⟨?_, not_mem_of_perp frozen_xbar_perp fpair13⟩
  rw [frozen_SX, perp_ofFn_iff]; exact f13_perp

lemma frozen_dZ : frozenCube.dZ = 2 := by
  apply le_antisymm
  · calc frozenCube.dZ ≤ (wt (lab [1, 3] : BVec (Fin 8)) : ℕ∞) := iInf₂_le _ frozen_w2_LZ
      _ = 2 := by
        have : wt (lab [1, 3] : BVec (Fin 8)) = 2 := by unfold wt supp lab; decide +kernel
        rw [this]; rfl
  · apply le_iInf₂
    intro v hv
    obtain ⟨h1, h2⟩ := hv
    have : 2 ≤ wt v := by
      by_contra hlt
      rw [frozen_SX, perp_ofFn_iff] at h1
      have h0 : v = 0 := wt_le1_zero hX hX_h1 v h1 (by omega)
      exact h2 (h0 ▸ Submodule.zero_mem _)
    exact_mod_cast this

/-! ## (F) Distances of the Carbon code -/

lemma gZ_h1 : ∀ a : Fin 12, ∃ j, gZ j a ≠ 0 := by unfold gZ lab; decide +kernel
lemma gZ_h2 : ∀ a b : Fin 12, a ≠ b → ∃ j, gZ j a + gZ j b ≠ 0 := by unfold gZ lab; decide +kernel
lemma gZ_h3 : ∀ a b c : Fin 12, a ≠ b → a ≠ c → b ≠ c → ∃ j, gZ j a + gZ j b + gZ j c ≠ 0 := by
  unfold gZ lab; decide +kernel
lemma gX_h1 : ∀ a : Fin 12, ∃ j, gX j a ≠ 0 := by unfold gX lab; decide +kernel
lemma gX_h2 : ∀ a b : Fin 12, a ≠ b → ∃ j, gX j a + gX j b ≠ 0 := by unfold gX lab; decide +kernel
lemma gX_h3 : ∀ a b c : Fin 12, a ≠ b → a ≠ c → b ≠ c → ∃ j, gX j a + gX j b + gX j c ≠ 0 := by
  unfold gX lab; decide +kernel

lemma carbon_dX : carbon.dX = 4 := by
  apply le_antisymm
  · calc carbon.dX ≤ (wt (toCarbon (frozenXbar 0)) : ℕ∞) := iInf₂_le _ (xbar_LX 0)
      _ = 4 := by
        have : wt (lab [1, 2, 5, 8] : BVec (Fin 12)) = 4 := by unfold wt supp lab; decide +kernel
        rw [tcX0, this]; rfl
  · apply le_iInf₂
    intro v hv
    obtain ⟨h1, h2⟩ := hv
    have : 4 ≤ wt v := by
      by_contra hlt
      rw [carbon_SZ, perp_ofFn_iff] at h1
      have h0 : v = 0 := wt_le3_zero gZ gZ_h1 gZ_h2 gZ_h3 v h1 (by omega)
      exact h2 (h0 ▸ Submodule.zero_mem _)
    exact_mod_cast this

lemma carbon_dZ : carbon.dZ = 4 := by
  apply le_antisymm
  · calc carbon.dZ ≤ (wt (toCarbon (frozenZbar 0)) : ℕ∞) := iInf₂_le _ (zbar_LZ 0)
      _ = 4 := by
        have : wt (lab [2, 3, 5, 8] : BVec (Fin 12)) = 4 := by unfold wt supp lab; decide +kernel
        rw [tcZ0, this]; rfl
  · apply le_iInf₂
    intro v hv
    obtain ⟨h1, h2⟩ := hv
    have : 4 ≤ wt v := by
      by_contra hlt
      rw [carbon_SX, perp_ofFn_iff] at h1
      have h0 : v = 0 := wt_le3_zero gX gX_h1 gX_h2 gX_h3 v h1 (by omega)
      exact h2 (h0 ▸ Submodule.zero_mem _)
    exact_mod_cast this

/-! ## (G) Validity and number of logical qubits -/

lemma gen_perp : ∀ i j : Fin 5, gZ j ⬝ᵥ gX i = 0 := by
  unfold gX gZ lab; decide +kernel

lemma carbon_valid : carbon.IsValid := by
  show carbon.SX ≤ perp carbon.SZ
  rw [carbon_SX, carbon_SZ]
  apply span_ofFn_le
  intro i
  rw [perp_ofFn_iff]
  exact gen_perp i

lemma gX_li : ∀ c : Fin 5 → ZMod 2, ∑ i, c i • gX i = 0 → ∀ i, c i = 0 := by
  unfold gX lab; decide +kernel
lemma gZ_li : ∀ c : Fin 5 → ZMod 2, ∑ i, c i • gZ i = 0 → ∀ i, c i = 0 := by
  unfold gZ lab; decide +kernel

lemma carbon_numLogical : carbon.numLogical = 2 := by
  unfold CSSCode.numLogical
  rw [finrank_perp, carbon_SX, carbon_SZ, finrank_span_list gX gX_li,
    finrank_span_list gZ gZ_li, Fintype.card_fin]

end P2M_7d19e5bb

open P2M_7d19e5bb in
theorem solution :
    (coupledCode frozenCube kernel402 carbonM 0).reindex finSumFinEquiv = carbon ∧
    kernel402.IsStabilizerState ∧
    (∀ j, toCarbon (frozenXbar j) ∈ carbon.LX) ∧ (∀ j, toCarbon (frozenZbar j) ∈ carbon.LZ) ∧
    (fun k => zImage carbonM (frozenZbar 0) (finSumFinEquiv.symm k)) =
      toCarbon (frozenZbar 0) + lab [9, 10, 11, 12] ∧
    frozenCube.dX = 4 ∧ frozenCube.dZ = 2 ∧ carbon.dX = 4 ∧ carbon.dZ = 4 ∧
    carbon.IsValid ∧ carbon.numLogical = 2 :=
  ⟨coupled_eq, kernel_stab, xbar_LX, zbar_LZ, zimage_eq, frozen_dX, frozen_dZ, carbon_dX,
    carbon_dZ, carbon_valid, carbon_numLogical⟩
