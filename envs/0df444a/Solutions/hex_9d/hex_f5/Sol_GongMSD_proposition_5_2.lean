-- Prove2me | solution 1 for GongMSD.proposition_5_2
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:36:22.149266+00:00
-- url     : https://prove2.me/submissions/db3cdf4d-b6ee-4de4-8e80-14f827d342a4

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

open GongMSD

namespace P2M_9df5028d

variable {F : Type*} [Field F] [DecidableEq F]

lemma minDistance_le {n : ℕ} (C : Submodule F (Fin n → F)) (c : Fin n → F) (hc : c ∈ C)
    (hne : c ≠ 0) : minDistance C ≤ (hammingNorm c : ℕ∞) :=
  iInf_le_of_le c (iInf_le_of_le hc (iInf_le _ hne))

lemma sum_split {M : Type*} [AddCommMonoid M] {n k : ℕ} (I : Fin k → Fin n)
    (hI : Function.Injective I) [Fintype {j : Fin n // j ∉ Set.range I}] (f : Fin n → M) :
    ∑ i, f i = ∑ t, f (I t) + ∑ j : {j : Fin n // j ∉ Set.range I}, f j.1 := by
  classical
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ Set.range I) f]
  congr 1
  · convert Fintype.sum_equiv (Equiv.ofInjective I hI).symm (fun i => f i.1) (fun t => f (I t))
      (fun i => by rw [Equiv.apply_ofInjective_symm hI]) using 2
    ext; simp
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext; simp

lemma hammingNorm_le_split {n k : ℕ} (I : Fin k → Fin n)
    [Fintype {j : Fin n // j ∉ Set.range I}] (w : Fin n → F) :
    hammingNorm w ≤ k + hammingNorm (fun j : {j : Fin n // j ∉ Set.range I} => w j.1) := by
  unfold hammingNorm
  calc (Finset.univ.filter (fun i => w i ≠ 0)).card
      ≤ (Finset.univ.image I ∪ (Finset.univ.filter
          (fun j : {j : Fin n // j ∉ Set.range I} => w j.1 ≠ 0)).image Subtype.val).card := by
        apply Finset.card_le_card
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        by_cases h : i ∈ Set.range I
        · obtain ⟨t, rfl⟩ := h
          exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        · apply Finset.mem_union_right
          exact Finset.mem_image.mpr ⟨⟨i, h⟩, by simp [hi], rfl⟩
    _ ≤ (Finset.univ.image I).card + ((Finset.univ.filter
          (fun j : {j : Fin n // j ∉ Set.range I} => w j.1 ≠ 0)).image Subtype.val).card :=
        Finset.card_union_le _ _
    _ ≤ k + (Finset.univ.filter (fun j : {j : Fin n // j ∉ Set.range I} => w j.1 ≠ 0)).card := by
        apply add_le_add
        · exact (Finset.card_image_le).trans (by simp)
        · exact Finset.card_image_le

lemma exists_systematic_family {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {k : ℕ} (R : V →ₗ[F] (Fin k → F)) (hR : Function.Surjective R) :
    ∃ c : Fin (Module.finrank F V) → V, LinearIndependent F c ∧
      ∀ a (b : Fin k), R (c a) b = if a.val = b.val then 1 else 0 := by
  classical
  set r := Module.finrank F (LinearMap.ker R) with hr
  have hrank : k + r = Module.finrank F V := by
    have := LinearMap.finrank_range_add_finrank_ker R
    rw [LinearMap.range_eq_top.mpr hR, finrank_top, Module.finrank_fin_fun] at this
    exact this
  choose pre hpre using fun b : Fin k => hR (fun a => if b = a then (1 : F) else 0)
  let bK := Module.finBasis F (LinearMap.ker R)
  have hbK : ∀ i, R (bK i : V) = 0 := fun i => LinearMap.mem_ker.mp (bK i).2
  let v : Fin k ⊕ Fin r → V := Sum.elim pre (fun i => (bK i : V))
  have hv : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fintype.sum_sum_type] at hg
    have hinl : ∀ b, g (Sum.inl b) = 0 := by
      intro b
      have := congrFun (congrArg R hg) b
      simp only [map_add, map_sum, map_smul, v, Sum.elim_inl, Sum.elim_inr, hpre, hbK,
        smul_zero, Finset.sum_const_zero, add_zero, map_zero, Finset.sum_apply, Pi.smul_apply,
        Pi.zero_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true] at this
      exact this
    have hli : LinearIndependent F (fun i => (bK i : V)) :=
      bK.linearIndependent.map' (LinearMap.ker R).subtype (Submodule.ker_subtype _)
    have hg' : ∑ i, g (Sum.inr i) • (bK i : V) = 0 := by
      simpa [v, hinl] using hg
    have hinr := Fintype.linearIndependent_iff.mp hli _ hg'
    rintro (b | i)
    · exact hinl b
    · exact hinr i
  let σ : Fin (Module.finrank F V) ≃ Fin k ⊕ Fin r :=
    (finCongr hrank.symm).trans finSumFinEquiv.symm
  have hσl : ∀ a b, σ a = Sum.inl b → a.val = b.val := by
    intro a b h
    have h' := congrArg finSumFinEquiv h
    simp only [σ, Equiv.trans_apply, Equiv.apply_symm_apply, finSumFinEquiv_apply_left] at h'
    have := congrArg Fin.val h'
    simpa using this
  have hσr : ∀ a i, σ a = Sum.inr i → a.val = k + i.val := by
    intro a i h
    have h' := congrArg finSumFinEquiv h
    simp only [σ, Equiv.trans_apply, Equiv.apply_symm_apply, finSumFinEquiv_apply_right] at h'
    have := congrArg Fin.val h'
    simpa using this
  refine ⟨v ∘ σ, hv.comp σ σ.injective, ?_⟩
  intro a b
  rcases h : σ a with b' | i
  · simp only [Function.comp, h, v, Sum.elim_inl]
    rw [hpre, hσl a b' h]
    simp [Fin.ext_iff]
  · simp only [Function.comp, h, v, Sum.elim_inr]
    rw [hbK, hσr a i h]
    have : k + i.val ≠ b.val := by omega
    simp [this]

end P2M_9df5028d

open Classical in
theorem solution {F : Type*} [Field F] [Fintype F] [DecidableEq F] (p : ℕ) [CharP F p]
    {n k : ℕ} (C : Submodule F (Fin n → F)) (Γ : Fin n → F) (e : Fin 3 → ℕ)
    (he : ∀ j, ∃ t : ℕ, e j = p ^ t) (hC : IsLambdaOrth e Γ C) (I : Fin k → Fin n)
    (hI : Function.Injective I) :
    let J := {j : Fin n // j ∉ Set.range I}
    let m := Module.finrank F C
    let IsSystematic : (Fin m → Fin n → F) → Prop := fun c =>
      (∀ a, c a ∈ C) ∧ LinearIndependent F c ∧
        ∀ a (b : Fin k), c a (I b) = if a.val = b.val then 1 else 0
    (k < minDistance C → ∀ c ∈ C, (∀ j, j ∉ Set.range I → c j = 0) → c = 0) ∧
    ((∀ y : Fin k → F, ∃ c ∈ C, ∀ a, c (I a) = y a) →
      (∀ c ∈ C, (∀ j, j ∉ Set.range I → c j = 0) → c = 0) →
      (∃ c, IsSystematic c) ∧
      ∀ c : Fin m → Fin n → F, IsSystematic c →
        let g : Fin m → J → F := fun a j => c a j.1
        LinearIndependent F g ∧
        (∀ a b d : Fin m, lambdaForm e (fun j : J => Γ j.1) (g a) (g b) (g d) =
          if h : a = b ∧ b = d ∧ a.val < k then -Γ (I ⟨a.val, h.2.2⟩) else 0) ∧
        minDistance C - k ≤ xDistance g k ∧ minDistance (orthSpace C) - k ≤ zDistance g k) := by
  intro J m IsSystematic
  refine ⟨?_, ?_⟩
  · -- part A
    intro hk c hc hsupp
    by_contra hne
    have h1 := P2M_9df5028d.minDistance_le C c hc hne
    have h2 : hammingNorm c ≤ k := by
      have := P2M_9df5028d.hammingNorm_le_split (F := F) I c
      have h0 : (fun j : {j : Fin n // j ∉ Set.range I} => c j.1) = 0 := by
        funext j; exact hsupp j.1 j.2
      rw [h0, hammingNorm_zero] at this
      simpa using this
    have h3 : (hammingNorm c : ℕ∞) ≤ k := by exact_mod_cast h2
    exact absurd (lt_of_lt_of_le hk (h1.trans h3)) (lt_irrefl _)
  · intro h1 h2
    let R : C →ₗ[F] (Fin k → F) := (LinearMap.funLeft F F I).comp C.subtype
    have hRsurj : Function.Surjective R := by
      intro y
      obtain ⟨c, hc, hcy⟩ := h1 y
      exact ⟨⟨c, hc⟩, funext hcy⟩
    have hrank : k + Module.finrank F (LinearMap.ker R) = m := by
      have := LinearMap.finrank_range_add_finrank_ker R
      rw [LinearMap.range_eq_top.mpr hRsurj, finrank_top, Module.finrank_fin_fun] at this
      exact this
    have hkm : k ≤ m := by omega
    refine ⟨?_, ?_⟩
    · -- existence of a systematic basis
      obtain ⟨c, hcli, hcR⟩ := P2M_9df5028d.exists_systematic_family R hRsurj
      refine ⟨fun a => (c a : Fin n → F), fun a => (c a).2, ?_, fun a b => hcR a b⟩
      exact hcli.map' C.subtype (Submodule.ker_subtype _)
    · intro c hc
      obtain ⟨hcC, hcli, hcI⟩ := hc
      intro g
      -- the rows `c a` span `C`
      have hspan : ∀ x ∈ C, ∃ μ : Fin m → F, ∑ a, μ a • c a = x := by
        intro x hx
        let c' : Fin m → C := fun a => ⟨c a, hcC a⟩
        have hli' : LinearIndependent F c' := LinearIndependent.of_comp C.subtype hcli
        have hsp := hli'.span_eq_top_of_card_eq_finrank' (by simp [m])
        have hxmem : (⟨x, hx⟩ : C) ∈ Submodule.span F (Set.range c') := by
          rw [hsp]; exact Submodule.mem_top
        obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hxmem
        refine ⟨μ, ?_⟩
        have := congrArg Subtype.val hμ
        simpa [c'] using this
      refine ⟨?_, ?_, ?_, ?_⟩
      · -- linear independence of the punctured rows
        rw [Fintype.linearIndependent_iff]
        intro μ hμ
        have hw : ∑ a, μ a • c a ∈ C :=
          Submodule.sum_mem _ (fun a _ => Submodule.smul_mem _ _ (hcC a))
        have hw0 : ∑ a, μ a • c a = 0 := by
          apply h2 _ hw
          intro j hj
          have := congrFun hμ ⟨j, hj⟩
          simpa [Finset.sum_apply, g] using this
        exact Fintype.linearIndependent_iff.mp hcli μ hw0
      · -- the trilinear identity
        intro a b d
        have hep : ∀ j, e j ≠ 0 := by
          intro j
          obtain ⟨t, ht⟩ := he j
          rw [ht]
          exact pow_ne_zero _ (CharP.char_ne_zero_of_finite F p)
        have hpow : ∀ (x : Fin m) (t : Fin k) (j : Fin 3),
            c x (I t) ^ e j = if x.val = t.val then 1 else 0 := by
          intro x t j
          rw [hcI]
          split_ifs
          · exact one_pow _
          · exact zero_pow (hep j)
        have hzero := hC (c a) (hcC a) (c b) (hcC b) (c d) (hcC d)
        unfold lambdaForm at hzero ⊢
        rw [P2M_9df5028d.sum_split I hI] at hzero
        have hIsum : ∑ t : Fin k, Γ (I t) * c a (I t) ^ e 0 * c b (I t) ^ e 1 * c d (I t) ^ e 2 =
            if h : a = b ∧ b = d ∧ a.val < k then Γ (I ⟨a.val, h.2.2⟩) else 0 := by
          simp only [hpow]
          split_ifs with h
          · obtain ⟨rfl, rfl, hak⟩ := h
            rw [Finset.sum_eq_single ⟨a.val, hak⟩]
            · simp
            · intro t _ ht
              have : a.val ≠ t.val := fun h' => ht (Fin.ext h'.symm)
              simp [this]
            · simp
          · apply Finset.sum_eq_zero
            intro t _
            by_cases h1 : a.val = t.val
            · by_cases h2 : b.val = t.val
              · by_cases h3 : d.val = t.val
                · exfalso; apply h
                  refine ⟨Fin.ext (h1.trans h2.symm), Fin.ext (h2.trans h3.symm), ?_⟩
                  have := t.isLt; omega
                · simp [h3]
              · simp [h2]
            · simp [h1]
        rw [hIsum] at hzero
        have hJ : ∑ j : J, Γ j.1 * g a j ^ e 0 * g b j ^ e 1 * g d j ^ e 2 =
            -(if h : a = b ∧ b = d ∧ a.val < k then Γ (I ⟨a.val, h.2.2⟩) else 0) := by
          rw [eq_neg_iff_add_eq_zero, add_comm]
          exact hzero
        rw [hJ]
        split_ifs <;> simp
      · -- X distance
        unfold xDistance xDistanceOf
        refine le_iInf fun v => le_iInf fun hv => le_iInf fun hvs => ?_
        obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hv
        have hex : ∃ a : Fin m, a.val < k ∧ μ a ≠ 0 := by
          by_contra hcon0
          have hcon : ∀ a : Fin m, a.val < k → μ a = 0 := fun a ha => by
            by_contra hne; exact hcon0 ⟨a, ha, hne⟩
          apply hvs
          rw [← hμ]
          apply Submodule.sum_mem
          intro a _
          by_cases ha : a.val < k
          · rw [hcon a ha, zero_smul]; exact Submodule.zero_mem _
          · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, by omega, rfl⟩)
        obtain ⟨a0, ha0k, ha0⟩ := hex
        set w := ∑ a, μ a • c a with hw_def
        have hwC : w ∈ C := Submodule.sum_mem _ (fun a _ => Submodule.smul_mem _ _ (hcC a))
        have hwI : w (I ⟨a0.val, ha0k⟩) = μ a0 := by
          simp only [hw_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hcI]
          rw [Finset.sum_eq_single a0]
          · simp
          · intro a _ ha
            have : a.val ≠ a0.val := fun h' => ha (Fin.ext h')
            simp [this]
          · simp
        have hwne : w ≠ 0 := by
          intro h0; apply ha0; rw [← hwI, h0]; rfl
        have hwJ : (fun j : J => w j.1) = v := by
          rw [← hμ]; funext j; simp [hw_def, Finset.sum_apply, g]
        have hle1 := P2M_9df5028d.minDistance_le C w hwC hwne
        have hle2 := P2M_9df5028d.hammingNorm_le_split I w
        rw [hwJ] at hle2
        rw [tsub_le_iff_left]
        calc minDistance C ≤ (hammingNorm w : ℕ∞) := hle1
          _ ≤ ((k + hammingNorm v : ℕ) : ℕ∞) := by exact_mod_cast hle2
          _ = (k : ℕ∞) + (hammingNorm v : ℕ∞) := by push_cast; rfl
      · -- Z distance
        unfold zDistance zDistanceOf
        refine le_iInf fun v => le_iInf fun hv1 => le_iInf fun hv2 => ?_
        let toM : Fin k → Fin m := Fin.castLE hkm
        let w : Fin n → F := Function.extend I (fun t => -(v ⬝ᵥ g (toM t)))
          (fun i => if h : i ∈ Set.range I then 0 else v ⟨i, h⟩)
        have hwI : ∀ t : Fin k, w (I t) = -(v ⬝ᵥ g (toM t)) := fun t =>
          hI.extend_apply _ _ t
        have hwJ : ∀ j : J, w j.1 = v j := by
          intro j
          have hj : ¬ ∃ t, I t = j.1 := j.2
          simp only [w]
          rw [Function.extend_apply' _ _ _ hj, dif_neg j.2]
        have hworth : ∀ a', w ⬝ᵥ c a' = 0 := by
          intro a'
          unfold dotProduct
          rw [P2M_9df5028d.sum_split I hI]
          simp only [hwI, hwJ, hcI]
          have hJ : ∑ j : J, v j * c a' j.1 = v ⬝ᵥ g a' := rfl
          rw [hJ]
          by_cases ha' : a'.val < k
          · rw [Finset.sum_eq_single ⟨a'.val, ha'⟩]
            · have : toM ⟨a'.val, ha'⟩ = a' := Fin.ext rfl
              simp [this]
            · intro t _ ht
              have : a'.val ≠ t.val := fun h' => ht (Fin.ext h'.symm)
              simp [this]
            · simp
          · have hst : g a' ∈ stabSpace g k := Submodule.subset_span ⟨a', by omega, rfl⟩
            rw [hv1 _ hst, add_zero]
            apply Finset.sum_eq_zero
            intro t _
            have : a'.val ≠ t.val := by have := t.isLt; omega
            simp [this]
        have hwC : w ∈ orthSpace C := by
          intro x hx
          obtain ⟨μ, rfl⟩ := hspan x hx
          rw [dotProduct_sum]
          apply Finset.sum_eq_zero
          intro a _
          rw [dotProduct_smul, hworth, smul_zero]
        have hvne : v ≠ 0 := by
          rintro rfl; apply hv2; intro x _; simp
        have hwne : w ≠ 0 := by
          intro h0; apply hvne; funext j; rw [← hwJ j, h0]; rfl
        have hle1 := P2M_9df5028d.minDistance_le (orthSpace C) w hwC hwne
        have hle2 := P2M_9df5028d.hammingNorm_le_split I w
        have hwJ' : (fun j : J => w j.1) = v := funext hwJ
        rw [hwJ'] at hle2
        rw [tsub_le_iff_left]
        calc minDistance (orthSpace C) ≤ (hammingNorm w : ℕ∞) := hle1
          _ ≤ ((k + hammingNorm v : ℕ) : ℕ∞) := by exact_mod_cast hle2
          _ = (k : ℕ∞) + (hammingNorm v : ℕ∞) := by push_cast; rfl
