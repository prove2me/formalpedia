-- Prove2me | solution 1 for DepthOneCSS.eq_14
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T06:20:49.613215+00:00
-- url     : https://prove2.me/submissions/4464f3e2-2f2c-4fbc-a98f-ffd88328d868

import Mathlib
import Definitions.hex_bf.hex_64.Def_DepthOneCSS_Coupling

open Finset Matrix DepthOneCSS

private theorem binary_cancel {A : Type*} [AddCommGroup A] [Module (ZMod 2) A]
    (x : A) : x + x = 0 := by
  rw [← one_smul (ZMod 2) x, ← add_smul, show (1 + 1 : ZMod 2) = 0 by decide, zero_smul]

private theorem perp_perp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Submodule (ZMod 2) (BVec ι)) : perp (perp A) = A := by
  apply LinearMap.BilinForm.orthogonal_orthogonal
  · have left (x : BVec ι) (hx : ∀ y : BVec ι, x ⬝ᵥ y = 0) : x = 0 := by
      funext i
      simpa [dotProduct_single] using hx (Pi.single i 1)
    exact ⟨left, fun x hx => left x fun y => (dotProduct_comm x y).trans (hx y)⟩
  · intro x y h
    exact (dotProduct_comm y x).trans h

section
variable {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]

omit [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ] in
private theorem join_parts (v : BVec (σ ⊕ κ)) :
    joinVec (seedPart v) (kernelPart v) = v := by
  funext i
  cases i <;> rfl

omit [DecidableEq σ] [DecidableEq κ] in
private theorem dot_join (a z : BVec σ) (u y : BVec κ) :
    joinVec a u ⬝ᵥ joinVec z y = a ⬝ᵥ z + u ⬝ᵥ y := by
  simp [dotProduct, Fintype.sum_sum_type, joinVec]

omit [DecidableEq σ] [DecidableEq κ] in
private theorem perp_prod (A : Submodule (ZMod 2) (BVec σ))
    (B : Submodule (ZMod 2) (BVec κ)) (v : BVec (σ ⊕ κ)) :
    v ∈ perp (prodSub A B) ↔ seedPart v ∈ perp A ∧ kernelPart v ∈ perp B := by
  constructor
  · intro h
    refine ⟨fun a ha => ?_, fun b hb => ?_⟩
    · have hh : joinVec a (0 : BVec κ) ⬝ᵥ v = 0 := h _ ⟨ha, B.zero_mem⟩
      rw [← join_parts v, dot_join, zero_dotProduct, add_zero] at hh
      exact hh
    · have hh : joinVec (0 : BVec σ) b ⬝ᵥ v = 0 := h _ ⟨A.zero_mem, hb⟩
      rw [← join_parts v, dot_join, zero_dotProduct, zero_add] at hh
      exact hh
  · rintro ⟨hA, hB⟩ v' hv'
    have ha : seedPart v' ⬝ᵥ seedPart v = 0 := hA _ hv'.1
    have hb : kernelPart v' ⬝ᵥ kernelPart v = 0 := hB _ hv'.2
    change v' ⬝ᵥ v = 0
    rw [← join_parts v', ← join_parts v, dot_join, ha, hb, add_zero]

private def zMap (M : Matrix σ κ (ZMod 2)) (v : BVec (σ ⊕ κ)) : BVec (σ ⊕ κ) :=
  joinVec (seedPart v) (kernelPart v + Mᵀ *ᵥ seedPart v)

omit [Fintype σ] [DecidableEq σ] [DecidableEq κ] in
private theorem x_invol (M : Matrix σ κ (ZMod 2)) :
    Function.Involutive (uMap M : BVec (σ ⊕ κ) → _) := by
  intro x
  funext j
  cases j with
  | inl i =>
    change (seedPart x i + (M *ᵥ kernelPart x) i) + (M *ᵥ kernelPart x) i = seedPart x i
    rw [add_assoc, binary_cancel, add_zero]
  | inr q => rfl

omit [DecidableEq σ] [Fintype κ] [DecidableEq κ] in
private theorem z_invol (M : Matrix σ κ (ZMod 2)) :
    Function.Involutive (zMap M : BVec (σ ⊕ κ) → _) := by
  intro x
  funext j
  cases j with
  | inl i => rfl
  | inr q =>
    change (kernelPart x q + (Mᵀ *ᵥ seedPart x) q) + (Mᵀ *ᵥ seedPart x) q = kernelPart x q
    rw [add_assoc, binary_cancel, add_zero]

omit [DecidableEq σ] [DecidableEq κ] in
private theorem pairing (M : Matrix σ κ (ZMod 2)) (v w : BVec (σ ⊕ κ)) :
    uMap M v ⬝ᵥ zMap M w = v ⬝ᵥ w := by
  unfold uMap zMap
  rw [dot_join, ← join_parts v, ← join_parts w, dot_join]
  change (seedPart v + M *ᵥ kernelPart v) ⬝ᵥ seedPart w +
    kernelPart v ⬝ᵥ (kernelPart w + Mᵀ *ᵥ seedPart w) = _
  rw [add_dotProduct, dotProduct_add, dotProduct_transpose_mulVec]
  calc
    _ = (seedPart v ⬝ᵥ seedPart w + kernelPart v ⬝ᵥ kernelPart w) +
        ((seedPart w ⬝ᵥ M *ᵥ kernelPart v) + (seedPart w ⬝ᵥ M *ᵥ kernelPart v)) := by
          rw [dotProduct_comm (M *ᵥ kernelPart v) (seedPart w)]
          abel
    _ = _ := by rw [binary_cancel, add_zero]

private theorem x_matrix (M : Matrix σ κ (ZMod 2)) (v : BVec (σ ⊕ κ)) :
    matE M 0 *ᵥ v = uMap M v := by
  rw [matE, fromBlocks_mulVec]
  simp [uMap, joinVec, Function.comp_def]
  rfl

private theorem z_matrix (M : Matrix σ κ (ZMod 2)) (v : BVec (σ ⊕ κ)) :
    matEinvT M 0 *ᵥ v = zMap M v := by
  rw [matEinvT, fromBlocks_mulVec]
  simp [zMap, joinVec, Function.comp_def]
  change joinVec (seedPart v) (Mᵀ *ᵥ seedPart v + kernelPart v) = _
  rw [add_comm]
  rfl

private theorem sx_mem (S : CSSCode σ) (K : CSSCode κ) (M : Matrix σ κ (ZMod 2))
    (v : BVec (σ ⊕ κ)) :
    uMap M v ∈ (coupledCode S K M 0).SX ↔ v ∈ prodSub S.SX K.SX := by
  change uMap M v ∈ (prodSub S.SX K.SX).map (matE M 0).mulVecLin ↔ _
  rw [Submodule.mem_map]
  simp only [mulVecLin_apply, x_matrix, (x_invol M).injective.eq_iff, exists_eq_right]

private theorem sz_mem (S : CSSCode σ) (K : CSSCode κ) (M : Matrix σ κ (ZMod 2))
    (v : BVec (σ ⊕ κ)) :
    zMap M v ∈ (coupledCode S K M 0).SZ ↔ v ∈ prodSub S.SZ K.SZ := by
  change zMap M v ∈ (prodSub S.SZ K.SZ).map (matEinvT M 0).mulVecLin ↔ _
  rw [Submodule.mem_map]
  simp only [mulVecLin_apply, z_matrix, (z_invol M).injective.eq_iff, exists_eq_right]

private theorem logicalX (S : CSSCode σ) (K : CSSCode κ) (hk : K.IsStabilizerState)
    (M : Matrix σ κ (ZMod 2)) (v : BVec (σ ⊕ κ)) :
    uMap M v ∈ (coupledCode S K M 0).LX ↔ seedPart v ∈ S.LX ∧ kernelPart v ∈ K.SX := by
  have hp : uMap M v ∈ perp (coupledCode S K M 0).SZ ↔ v ∈ perp (prodSub S.SZ K.SZ) := by
    constructor
    · intro h w hw
      have hh : zMap M w ⬝ᵥ uMap M v = 0 := h _ ((sz_mem S K M w).2 hw)
      change w ⬝ᵥ v = 0
      rwa [dotProduct_comm, pairing, dotProduct_comm] at hh
    · intro h w hw
      obtain ⟨w', rfl⟩ := (z_invol M).surjective w
      have hh : w' ⬝ᵥ v = 0 := h _ ((sz_mem S K M w').1 hw)
      change zMap M w' ⬝ᵥ uMap M v = 0
      rwa [dotProduct_comm, pairing, dotProduct_comm]
  change (_ ∈ perp _ ∧ _ ∉ (coupledCode S K M 0).SX) ↔ (_ ∈ perp S.SZ ∧ _ ∉ S.SX) ∧ _
  rw [hp, perp_prod, sx_mem, ← hk]
  change (_ ∧ _) ∧ ¬ (_ ∧ _) ↔ _
  tauto

private theorem logicalZ (S : CSSCode σ) (K : CSSCode κ) (hk : K.IsStabilizerState)
    (M : Matrix σ κ (ZMod 2)) (v : BVec (σ ⊕ κ)) :
    zMap M v ∈ (coupledCode S K M 0).LZ ↔ seedPart v ∈ S.LZ ∧ kernelPart v ∈ K.SZ := by
  have hp : zMap M v ∈ perp (coupledCode S K M 0).SX ↔ v ∈ perp (prodSub S.SX K.SX) := by
    constructor
    · intro h w hw
      have hh : uMap M w ⬝ᵥ zMap M v = 0 := h _ ((sx_mem S K M w).2 hw)
      change w ⬝ᵥ v = 0
      rwa [pairing] at hh
    · intro h w hw
      obtain ⟨w', rfl⟩ := (x_invol M).surjective w
      have hh : w' ⬝ᵥ v = 0 := h _ ((sx_mem S K M w').1 hw)
      change uMap M w' ⬝ᵥ zMap M v = 0
      rwa [pairing]
  have hk' : perp K.SX = K.SZ := by
    change K.SX = perp K.SZ at hk
    rw [hk, perp_perp]
  change (_ ∈ perp _ ∧ _ ∉ (coupledCode S K M 0).SZ) ↔ (_ ∈ perp S.SX ∧ _ ∉ S.SZ) ∧ _
  rw [hp, perp_prod, sz_mem, hk']
  change (_ ∧ _) ∧ ¬ (_ ∧ _) ↔ _
  tauto

private theorem seed_weight (M : Matrix σ κ (ZMod 2)) (hd : SetsDisjoint M)
    (v : BVec (σ ⊕ κ)) : wt (seedPart v) ≤ wt (uMap M v) := by
  classical
  let label : σ ⊕ κ → Option σ
    | Sum.inl i => some i
    | Sum.inr q => if h : ∃ i, M i q = 1 then some h.choose else none
  have hs : (supp (seedPart v)).map ⟨some, Option.some_injective _⟩ ⊆
      (supp (uMap M v)).image label := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    have hi' : seedPart v i ≠ 0 := by simpa [supp] using hi
    by_cases h : uMap M v (Sum.inl i) = 0
    · have hn : (M *ᵥ kernelPart v) i ≠ 0 := by
        intro he
        apply hi'
        change seedPart v i + (M *ᵥ kernelPart v) i = 0 at h
        simpa [he] using h
      obtain ⟨q, hq⟩ : ∃ q, M i q * kernelPart v q ≠ 0 := by
        by_contra! he
        exact hn (Finset.sum_eq_zero fun q _ => he q)
      have hM : M i q = 1 :=
        ((by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) _).resolve_left (left_ne_zero_of_mul hq)
      have hq' : uMap M v (Sum.inr q) ≠ 0 := right_ne_zero_of_mul hq
      refine Finset.mem_image.mpr ⟨Sum.inr q, by simpa [supp] using hq', ?_⟩
      have he : ∃ j, M j q = 1 := ⟨i, hM⟩
      change (if h : ∃ j, M j q = 1 then some h.choose else none) = some i
      rw [dif_pos he, hd q _ i he.choose_spec hM]
    · exact Finset.mem_image.mpr ⟨Sum.inl i, by simpa [supp] using h, rfl⟩
  simpa [wt] using (Finset.card_le_card hs).trans Finset.card_image_le

private theorem weight_inl (z : BVec σ) : wt (inlVec z : BVec (σ ⊕ κ)) = wt z := by
  have h : supp (inlVec z : BVec (σ ⊕ κ)) = (supp z).map Function.Embedding.inl := by
    ext x
    cases x with
    | inl i =>
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_map, Function.Embedding.inl_apply, Sum.inl.injEq, exists_eq_right]
      rfl
    | inr q =>
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_map, Function.Embedding.inl_apply, Sum.inl_ne_inr, and_false, exists_false]
      change (0 : ZMod 2) ≠ 0 ↔ False
      simp
  simp [wt, h]

end

theorem solution {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]
    (S : CSSCode σ) (K : CSSCode κ) (_hS : S.IsValid) (hK0 : K.IsStabilizerState)
    (M : Matrix σ κ (ZMod 2)) :
    (SetsDisjoint M → (coupledCode S K M 0).dX = S.dX) ∧
    (coupledCode S K M 0).dZ = ⨅ z ∈ S.LZ, ⨅ y ∈ K.SZ, (wt (inrVec y + zImage M z) : ℕ∞) := by
  classical
  constructor
  · intro hd
    apply le_antisymm
    · refine le_iInf fun a => le_iInf fun ha => ?_
      have hl : uMap M (inlVec a) ∈ (coupledCode S K M 0).LX :=
        (logicalX S K hK0 M _).2 ⟨ha, K.SX.zero_mem⟩
      have he : uMap M (inlVec a) = inlVec a := by
        change joinVec (a + M *ᵥ (0 : BVec κ)) (0 : BVec κ) = joinVec a 0
        rw [mulVec_zero, add_zero]
      rw [he] at hl
      rw [← weight_inl (κ := κ) a]
      exact iInf_le_of_le (inlVec a) (iInf_le _ hl)
    · refine le_iInf fun x => le_iInf fun hx => ?_
      obtain ⟨v, rfl⟩ := (x_invol M).surjective x
      have hs := ((logicalX S K hK0 M v).1 hx).1
      exact (iInf_le_of_le (seedPart v) (iInf_le _ hs)).trans (by exact_mod_cast seed_weight M hd v)
  · have he (z : BVec σ) (y : BVec κ) :
        zMap M (joinVec z y) = inrVec y + zImage M z := by
      funext i
      cases i with
      | inl j => change z j = 0 + z j; rw [zero_add]
      | inr q => rfl
    apply le_antisymm
    · refine le_iInf fun z => le_iInf fun hz => le_iInf fun y => le_iInf fun hy => ?_
      have hh := (logicalZ S K hK0 M (joinVec z y)).2 ⟨hz, hy⟩
      rw [he] at hh
      exact iInf_le_of_le (inrVec y + zImage M z) (iInf_le _ hh)
    · refine le_iInf fun v => le_iInf fun hv => ?_
      obtain ⟨w, rfl⟩ := (z_invol M).surjective v
      obtain ⟨hz, hy⟩ := (logicalZ S K hK0 M w).1 hv
      rw [← join_parts w, he]
      exact iInf_le_of_le (seedPart w) (iInf_le_of_le hz (iInf_le_of_le (kernelPart w) (iInf_le _ hy)))
