-- Prove2me | solution 1 for TransvCZAlmostGood.proposition_5_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T00:40:05.028844+00:00
-- url     : https://prove2.me/submissions/c5de8778-35ee-4774-8d1c-3de02014d302

import Mathlib
import Definitions.hex_ac.hex_c7.Def_TransvCZAlmostGood_Covering

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open TransvCZAlmostGood
open Classical

namespace P53

variable {Xt X : Type} [PartialOrder Xt] [Fintype Xt] [CellPoset Xt]
  [PartialOrder X] [Fintype X] [CellPoset X]

lemma dim_sd {Y : Type} [PartialOrder Y] [Fintype Y] (ρ : SD Y) : dim ρ = ρ.1.card - 1 := rfl

lemma card_pos_sd {Y : Type} [PartialOrder Y] (ρ : SD Y) : 0 < ρ.1.card := Finset.card_pos.mpr ρ.2.1

lemma joined_sd {Y : Type} [PartialOrder Y] [Fintype Y] {ρ ρ' : SD Y} :
    TransvCZAlmostGood.Joined ρ' ρ ↔ ρ'.1 ⊂ ρ.1 ∧ ρ.1.card = ρ'.1.card + 1 := by
  unfold TransvCZAlmostGood.Joined
  rw [dim_sd, dim_sd]
  have h1 := card_pos_sd ρ
  have h2 := card_pos_sd ρ'
  constructor
  · rintro ⟨h, h'⟩; exact ⟨h, by omega⟩
  · rintro ⟨h, h'⟩; exact ⟨h, by omega⟩

variable {P : Xt → X} (hP : IsCovering P)
include hP

lemma inj_below {a x y : Xt} (hx : x ≤ a) (hy : y ≤ a) (h : P x = P y) : x = y :=
  le_antisymm (hP.reflect a x y hx hy h.le) (hP.reflect a y x hy hx h.ge)

lemma lt_below {a x y : Xt} (hx : x ≤ a) (hy : y ≤ a) : x < y ↔ P x < P y := by
  constructor
  · intro h
    refine lt_of_le_of_ne (hP.mono h.le) ?_
    intro he
    exact h.ne (inj_below hP hx hy he)
  · intro h
    refine lt_of_le_of_ne (hP.reflect a x y hx hy h.le) ?_
    intro he
    exact h.ne (by rw [he])

omit hP in
/-- the lift of `τ ≤ P a` below `a` -/
noncomputable def liftB (P : Xt → X) (a : Xt) (τ : X) : Xt :=
  if h : ∃ b, b ≤ a ∧ P b = τ then Classical.choose h else a

lemma liftB_spec {a : Xt} {τ : X} (h : τ ≤ P a) : liftB P a τ ≤ a ∧ P (liftB P a τ) = τ := by
  have hex := hP.lift_below a τ h
  unfold liftB
  rw [dif_pos hex]
  exact Classical.choose_spec hex

lemma liftB_eq {a b : Xt} (hb : b ≤ a) : liftB P a (P b) = b := by
  have := liftB_spec hP (hP.mono hb)
  exact inj_below hP this.1 hb this.2

lemma liftB_mono {a : Xt} {τ τ' : X} (h : τ ≤ τ') (h' : τ' ≤ P a) : liftB P a τ ≤ liftB P a τ' := by
  have h1 := liftB_spec hP (le_trans h h')
  have h2 := liftB_spec hP h'
  exact hP.reflect a _ _ h1.1 h2.1 (by rw [h1.2, h2.2]; exact h)

/-- injectivity of `P` on a simplex of `sd X̃` -/
lemma inj_simp (ρ : SD Xt) {x y : Xt} (hx : x ∈ ρ.1) (hy : y ∈ ρ.1) (h : P x = P y) : x = y :=
  inj_below hP (le_carrier ρ hx) (le_carrier ρ hy) h

lemma card_sdMap (ρ : SD Xt) : (sdMap P hP.mono ρ).1.card = ρ.1.card := by
  show (ρ.1.image P).card = ρ.1.card
  exact Finset.card_image_of_injOn (fun x hx y hy h => inj_simp hP ρ hx hy h)

lemma dim_sdMap (ρ : SD Xt) : dim (sdMap P hP.mono ρ) = dim ρ := by
  rw [dim_sd, dim_sd, card_sdMap hP]

lemma carrier_sdMap (ρ : SD Xt) : carrier (sdMap P hP.mono ρ) = P (carrier ρ) := by
  apply le_antisymm
  · have hm := carrier_mem (sdMap P hP.mono ρ)
    change carrier (sdMap P hP.mono ρ) ∈ ρ.1.image P at hm
    obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp hm
    rw [← hxe]
    exact hP.mono (le_carrier ρ hx)
  · apply le_carrier
    show P (carrier ρ) ∈ ρ.1.image P
    exact Finset.mem_image_of_mem P (carrier_mem ρ)

/-- the lift of a simplex `ρ` with `s(ρ) ≤ P a` below `a` -/
noncomputable def liftC (a : Xt) (ρ : SD X) (h : carrier ρ ≤ P a) : SD Xt :=
  ⟨ρ.1.image (liftB P a), ρ.2.1.image _, by
    intro x hx y hy hxy
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
    obtain ⟨τ, hτ, rfl⟩ := hx
    obtain ⟨τ', hτ', rfl⟩ := hy
    have h1 : τ ≤ P a := le_trans (le_carrier ρ hτ) h
    have h2 : τ' ≤ P a := le_trans (le_carrier ρ hτ') h
    by_cases he : τ = τ'
    · subst he; exact absurd rfl hxy
    · rcases ρ.2.2 hτ hτ' he with h3 | h3
      · exact Or.inl (liftB_mono hP h3 h2)
      · exact Or.inr (liftB_mono hP h3 h1)⟩

lemma liftC_val (a : Xt) (ρ : SD X) (h : carrier ρ ≤ P a) :
    (liftC hP a ρ h).1 = ρ.1.image (liftB P a) := rfl

lemma liftC_le (a : Xt) (ρ : SD X) (h : carrier ρ ≤ P a) : ∀ x ∈ (liftC hP a ρ h).1, x ≤ a := by
  intro x hx
  rw [liftC_val] at hx
  obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hx
  exact (liftB_spec hP (le_trans (le_carrier ρ hτ) h)).1

lemma sdMap_liftC (a : Xt) (ρ : SD X) (h : carrier ρ ≤ P a) :
    sdMap P hP.mono (liftC hP a ρ h) = ρ := by
  apply Subtype.ext
  show (ρ.1.image (liftB P a)).image P = ρ.1
  rw [Finset.image_image]
  conv_rhs => rw [← Finset.image_id (s := ρ.1)]
  apply Finset.image_congr
  intro τ hτ
  exact (liftB_spec hP (le_trans (le_carrier ρ hτ) h)).2

lemma carrier_liftC (a : Xt) (ρ : SD X) (h : carrier ρ = P a) :
    carrier (liftC hP a ρ h.le) = a := by
  apply le_antisymm
  · exact liftC_le hP a ρ h.le _ (carrier_mem _)
  · apply le_carrier
    rw [liftC_val]
    have : liftB P a (carrier ρ) = a := by rw [h]; exact liftB_eq hP le_rfl
    have hm := Finset.mem_image_of_mem (liftB P a) (carrier_mem ρ)
    rw [this] at hm
    exact hm

lemma eq_liftC (a : Xt) (ρ : SD X) (h : carrier ρ ≤ P a) (ρt : SD Xt)
    (h1 : sdMap P hP.mono ρt = ρ) (h2 : carrier ρt ≤ a) : ρt = liftC hP a ρ h := by
  apply Subtype.ext
  rw [liftC_val, ← h1]
  show ρt.1 = (ρt.1.image P).image (liftB P a)
  rw [Finset.image_image]
  conv_lhs => rw [← Finset.image_id (s := ρt.1)]
  apply Finset.image_congr
  intro x hx
  exact (liftB_eq hP (le_trans (le_carrier ρt hx) h2)).symm


omit hP

/-- boundary of a basis vector, for any cell poset -/
lemma bdry_single {Y : Type} [PartialOrder Y] [Fintype Y] [CellPoset Y] (K : Type) [Field K] (y : Y) :
    bdry K (Pi.single y (1 : K)) = ∑ y' ∈ Finset.univ.filter (fun y' => TransvCZAlmostGood.Joined y' y),
      Pi.single y' (1 : K) := by
  funext z
  simp only [bdry, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.single_apply]
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

lemma apply_sum {Y Z : Type} [Fintype Y] [DecidableEq Y] {K : Type} [Field K]
    (L : (Y → K) →ₗ[K] (Z → K)) (x : Y → K) (z : Z) :
    L x z = ∑ y, x y * L (Pi.single y 1) z := by
  conv_lhs => rw [show x = ∑ y, x y • Pi.single y (1 : K) by
    funext t; simp [Finset.sum_apply, Pi.single_apply]]
  rw [map_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro y _
  rw [map_smul, Pi.smul_apply, smul_eq_mul]

lemma pushChain_apply {Y Z : Type} [Fintype Y] {K : Type} [Field K] (f : Y → Z) (x : Y → K) (z : Z) :
    pushChain K f x z = ∑ b ∈ Finset.univ.filter (fun b => f b = z), x b := by
  simp only [pushChain, LinearMap.pi_apply, LinearMap.coe_sum, Finset.sum_apply, LinearMap.proj_apply]

lemma pushChain_single {Y Z : Type} [Fintype Y] [DecidableEq Z] {K : Type} [Field K] (f : Y → Z) (y : Y) :
    pushChain K f (Pi.single y 1) = Pi.single (f y) 1 := by
  funext z
  rw [pushChain_apply]
  simp only [Pi.single_apply]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : f y = z
  · subst h; simp
  · rw [if_neg h, if_neg (Ne.symm h)]

lemma transfer_apply {Y Z : Type} {K : Type} [Field K] (f : Y → Z) (x : Z → K) (y : Y) :
    transferChain K f x y = x (f y) := rfl

include hP

section coefs

variable {K : Type} [Field K] (A : (SD X → K) →ₗ[K] (X → K))

/-- the lifted coefficients -/
noncomputable def coefT (ρt : SD Xt) (b : Xt) : K :=
  if b ≤ carrier ρt then A (Pi.single (sdMap P hP.mono ρt) 1) (P b) else 0

noncomputable def mkAt : (SD Xt → K) →ₗ[K] (Xt → K) where
  toFun f b := ∑ ρt, f ρt * coefT hP A ρt b
  map_add' f g := by
    funext b
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c f := by
    funext b
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

lemma mkAt_single (ρt : SD Xt) : mkAt hP A (Pi.single ρt 1) = coefT hP A ρt := by
  funext b
  simp only [mkAt, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single ρt]
  · simp
  · intro c _ hc; simp [Pi.single_apply, hc]
  · simp


variable (hA : IsApproxInverse A)
include hA

lemma coefT_ne {ρt : SD Xt} {b : Xt} (h : coefT hP A ρt b ≠ 0) :
    b ≤ carrier ρt ∧ A (Pi.single (sdMap P hP.mono ρt) 1) (P b) ≠ 0 := by
  unfold coefT at h
  by_cases hb : b ≤ carrier ρt
  · rw [if_pos hb] at h; exact ⟨hb, h⟩
  · rw [if_neg hb] at h; exact absurd rfl h

lemma At_carrier (ρt : SD Xt) (b : Xt) (h : mkAt hP A (Pi.single ρt 1) b ≠ 0) :
    b ≤ carrier ρt ∧ dim b = dim ρt := by
  rw [mkAt_single] at h
  obtain ⟨h1, h2⟩ := coefT_ne hP A hA h
  have h3 := (hA.carrier_cond _ _ h2).2
  refine ⟨h1, ?_⟩
  rw [← hP.dim_eq b, h3, dim_sdMap hP]

lemma At_push : pushChain K P ∘ₗ mkAt hP A = A ∘ₗ pushChain K (sdMap P hP.mono) := by
  apply LinearMap.pi_ext
  intro ρt c
  have hsc : (Pi.single ρt c : SD Xt → K) = c • Pi.single ρt 1 := by
    rw [← Pi.single_smul', smul_eq_mul, mul_one]
  rw [hsc, map_smul, map_smul]
  congr 1
  simp only [LinearMap.coe_comp, Function.comp_apply]
  rw [mkAt_single, pushChain_single]
  funext σ
  rw [pushChain_apply]
  set ρ := sdMap P hP.mono ρt
  by_cases hz : A (Pi.single ρ 1) σ = 0
  · rw [hz]
    apply Finset.sum_eq_zero
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    unfold coefT
    split_ifs
    · rw [hb]; exact hz
    · rfl
  · have hσ : σ ≤ P (carrier ρt) := by
      have := (hA.carrier_cond ρ σ hz).1
      rwa [carrier_sdMap hP] at this
    obtain ⟨hb0, hPb0⟩ := liftB_spec hP hσ
    rw [Finset.sum_eq_single (liftB P (carrier ρt) σ)]
    · unfold coefT
      rw [if_pos hb0, hPb0]
    · intro b hb hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      unfold coefT
      split_ifs with hle
      · exfalso
        apply hne
        exact inj_below hP hle hb0 (by rw [hb, hPb0])
      · rfl
    · intro hn
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn
      exact absurd hPb0 hn

lemma At_transfer :
    mkAt hP A ∘ₗ transferChain K (sdMap P hP.mono) = transferChain K P ∘ₗ A := by
  apply LinearMap.pi_ext
  intro ρ c
  have hsc : (Pi.single ρ c : SD X → K) = c • Pi.single ρ 1 := by
    rw [← Pi.single_smul', smul_eq_mul, mul_one]
  rw [hsc, map_smul, map_smul]
  congr 1
  simp only [LinearMap.coe_comp, Function.comp_apply]
  funext b
  rw [transfer_apply]
  simp only [mkAt, LinearMap.coe_mk, AddHom.coe_mk, transfer_apply]
  by_cases hz : A (Pi.single ρ 1) (P b) = 0
  · rw [hz]
    apply Finset.sum_eq_zero
    intro ρt _
    by_cases h1 : sdMap P hP.mono ρt = ρ
    · unfold coefT
      rw [h1]
      split_ifs
      · rw [hz, mul_zero]
      · rw [mul_zero]
    · simp [Pi.single_apply, h1]
  · have hPb : P b ≤ carrier ρ := (hA.carrier_cond ρ (P b) hz).1
    obtain ⟨at0, ⟨hat1, hat2⟩, hatu⟩ := hP.lift_unique (carrier ρ) b hPb
    set ρt0 := liftC hP at0 ρ (le_of_eq hat1.symm) with hρt0
    have hc0 : carrier ρt0 = at0 := carrier_liftC hP at0 ρ hat1.symm
    rw [Finset.sum_eq_single ρt0]
    · rw [sdMap_liftC, Pi.single_eq_same, one_mul]
      unfold coefT
      rw [hc0, if_pos hat2, sdMap_liftC]
    · intro ρt _ hne
      by_cases h1 : sdMap P hP.mono ρt = ρ
      · unfold coefT
        split_ifs with hle
        · exfalso
          apply hne
          have hca : carrier ρt = at0 := by
            apply hatu
            refine ⟨?_, hle⟩
            rw [← carrier_sdMap hP, h1]
          exact eq_liftC hP at0 ρ (le_of_eq hat1.symm) ρt h1 (le_of_eq hca)
        · rw [mul_zero]
      · simp [Pi.single_apply, h1]
    · simp


lemma At_chain : bdry K ∘ₗ mkAt hP A = mkAt hP A ∘ₗ bdry K := by
  apply LinearMap.pi_ext
  intro ρt cc
  have hsc : (Pi.single ρt cc : SD Xt → K) = cc • Pi.single ρt 1 := by
    rw [← Pi.single_smul', smul_eq_mul, mul_one]
  rw [hsc, map_smul, map_smul]
  congr 1
  simp only [LinearMap.coe_comp, Function.comp_apply]
  rw [mkAt_single, bdry_single, map_sum]
  funext c
  simp only [Finset.sum_apply, mkAt_single]
  simp only [bdry, LinearMap.coe_mk, AddHom.coe_mk]
  set ρ := sdMap P hP.mono ρt with hρ
  have hAc := congrFun (congrArg (fun F => F (Pi.single ρ 1)) hA.chain_map) (P c)
  simp only [LinearMap.coe_comp, Function.comp_apply, bdry_single, map_sum, Finset.sum_apply] at hAc
  simp only [bdry, LinearMap.coe_mk, AddHom.coe_mk] at hAc
  by_cases hc : c ≤ carrier ρt
  · calc ∑ b ∈ Finset.univ.filter (fun b => TransvCZAlmostGood.Joined c b), coefT hP A ρt b
        = ∑ σ ∈ Finset.univ.filter (fun σ => TransvCZAlmostGood.Joined (P c) σ), A (Pi.single ρ 1) σ := by
          apply Finset.sum_bij_ne_zero (fun b _ _ => P b)
          · intro b hb hne
            obtain ⟨h1, h2⟩ := coefT_ne hP A hA hne
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
            refine ⟨(lt_below hP hc h1).mp hb.1, ?_⟩
            rw [hP.dim_eq, hP.dim_eq]; exact hb.2
          · intro b1 hb1 hne1 b2 hb2 hne2 heq
            exact inj_below hP (coefT_ne hP A hA hne1).1 (coefT_ne hP A hA hne2).1 heq
          · intro σ hσ hne
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
            have hσa : σ ≤ P (carrier ρt) := by
              have := (hA.carrier_cond ρ σ hne).1
              rwa [hρ, carrier_sdMap hP] at this
            obtain ⟨hb1, hb2⟩ := liftB_spec hP hσa
            have hmem : TransvCZAlmostGood.Joined c (liftB P (carrier ρt) σ) := by
              refine ⟨(lt_below hP hc hb1).mpr (by rw [hb2]; exact hσ.1), ?_⟩
              rw [← hP.dim_eq, hb2, hσ.2, hP.dim_eq]
            have hcoef : coefT hP A ρt (liftB P (carrier ρt) σ) = A (Pi.single ρ 1) σ := by
              unfold coefT; rw [if_pos hb1, hb2]
            refine ⟨liftB P (carrier ρt) σ, by simpa using hmem, by rw [hcoef]; exact hne, hb2⟩
          · intro b hb hne
            obtain ⟨h1, h2⟩ := coefT_ne hP A hA hne
            unfold coefT; rw [if_pos h1]
      _ = ∑ ρ' ∈ Finset.univ.filter (fun ρ' => TransvCZAlmostGood.Joined ρ' ρ), A (Pi.single ρ' 1) (P c) := hAc
      _ = ∑ ρt' ∈ Finset.univ.filter (fun ρt' => TransvCZAlmostGood.Joined ρt' ρt), coefT hP A ρt' c := by
          symm
          apply Finset.sum_bij_ne_zero (fun ρt' _ _ => sdMap P hP.mono ρt')
          · intro ρt' hρt' hne
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρt' ⊢
            rw [joined_sd] at hρt' ⊢
            have hc1 := card_sdMap hP ρt'
            have hc2 := card_sdMap hP ρt
            rw [← hρ] at hc2
            refine ⟨Finset.ssubset_iff_subset_ne.mpr ⟨Finset.image_subset_image hρt'.1.subset, ?_⟩, ?_⟩
            · intro heq
              have := congrArg Finset.card heq
              change (sdMap P hP.mono ρt').1.card = ρ.1.card at this
              omega
            · omega
          · intro ρ1 h1 hne1 ρ2 h2 hne2 heq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            rw [joined_sd] at h1 h2
            have hsub : ∀ (u v : SD Xt), u.1 ⊆ ρt.1 → v.1 ⊆ ρt.1 →
                sdMap P hP.mono u = sdMap P hP.mono v → u.1 ⊆ v.1 := by
              intro u v hu hv he x hx
              have : P x ∈ (sdMap P hP.mono v).1 := by
                rw [← he]; exact Finset.mem_image_of_mem P hx
              obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp this
              have := inj_simp hP ρt (hv hy) (hu hx) hyx
              rw [← this]; exact hy
            apply Subtype.ext
            exact Finset.Subset.antisymm (hsub ρ1 ρ2 h1.1.subset h2.1.subset heq)
              (hsub ρ2 ρ1 h2.1.subset h1.1.subset heq.symm)
          · intro ρ' hρ' hne
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ'
            rw [joined_sd] at hρ'
            have hne' : (ρt.1.filter (fun x => P x ∈ ρ'.1)).Nonempty := by
              obtain ⟨τ, hτ⟩ := ρ'.2.1
              have : τ ∈ ρ.1 := hρ'.1.subset hτ
              obtain ⟨x, hx, hxτ⟩ := Finset.mem_image.mp this
              exact ⟨x, Finset.mem_filter.mpr ⟨hx, by rw [hxτ]; exact hτ⟩⟩
            set ρt' : SD Xt := ⟨ρt.1.filter (fun x => P x ∈ ρ'.1),
              (sdOSC Xt).down ρt.1 ρt.2 _ (Finset.filter_subset _ _) hne'⟩ with hρt'
            have himg : sdMap P hP.mono ρt' = ρ' := by
              apply Subtype.ext
              show (ρt.1.filter (fun x => P x ∈ ρ'.1)).image P = ρ'.1
              ext τ
              simp only [Finset.mem_image, Finset.mem_filter]
              constructor
              · rintro ⟨x, ⟨_, hx⟩, rfl⟩; exact hx
              · intro hτ
                have : τ ∈ ρ.1 := hρ'.1.subset hτ
                obtain ⟨x, hx, hxτ⟩ := Finset.mem_image.mp this
                exact ⟨x, ⟨hx, by rw [hxτ]; exact hτ⟩, hxτ⟩
            have hjoin : TransvCZAlmostGood.Joined ρt' ρt := by
              rw [joined_sd]
              have hc1 := card_sdMap hP ρt'
              have hc2 := card_sdMap hP ρt
              rw [himg] at hc1
              have hcρ : ρ.1.card = ρ'.1.card + 1 := hρ'.2
              refine ⟨Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩, ?_⟩
              · intro heq
                have := congrArg Finset.card heq
                change ρt'.1.card = ρt.1.card at this
                change ρ.1.card = ρt.1.card at hc2
                omega
              · change ρ.1.card = ρt.1.card at hc2
                omega
            have hcle : c ≤ carrier ρt' := by
              have h1 := (hA.carrier_cond ρ' (P c) hne).1
              rw [← himg, carrier_sdMap hP] at h1
              exact hP.reflect (carrier ρt) c (carrier ρt') hc (carrier_monotone hjoin.1.le) h1
            refine ⟨ρt', by simpa using hjoin, ?_, himg⟩
            unfold coefT
            rw [if_pos hcle, himg]
            exact hne
          · intro ρt' hρt' hne
            obtain ⟨h1, h2⟩ := coefT_ne hP A hA hne
            unfold coefT; rw [if_pos h1]
  · have hl : ∑ b ∈ Finset.univ.filter (fun b => TransvCZAlmostGood.Joined c b), coefT hP A ρt b = 0 := by
      apply Finset.sum_eq_zero
      intro b hb
      by_contra hne
      obtain ⟨h1, h2⟩ := coefT_ne hP A hA hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      exact hc (le_trans hb.1.le h1)
    have hr : ∑ ρt' ∈ Finset.univ.filter (fun ρt' => TransvCZAlmostGood.Joined ρt' ρt), coefT hP A ρt' c = 0 := by
      apply Finset.sum_eq_zero
      intro ρt' hρt'
      by_contra hne
      obtain ⟨h1, h2⟩ := coefT_ne hP A hA hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρt'
      exact hc (le_trans h1 (carrier_monotone hρt'.1.le))
    rw [hl, hr]


lemma At_left : mkAt hP A ∘ₗ subdivMap K Xt = LinearMap.id := by
  apply LinearMap.pi_ext
  intro b cc
  have hsc : (Pi.single b cc : Xt → K) = cc • Pi.single b 1 := by
    rw [← Pi.single_smul', smul_eq_mul, mul_one]
  rw [hsc, map_smul, LinearMap.id_apply]
  congr 1
  simp only [LinearMap.coe_comp, Function.comp_apply]
  funext c
  simp only [mkAt, LinearMap.coe_mk, AddHom.coe_mk, subdivMap]
  by_cases hcb : c ≤ b
  · -- use the left inverse property of `A` at `P b`
    have hL := congrFun (congrArg (fun F => F (Pi.single (P b) 1)) hA.left_inv) (P c)
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply] at hL
    rw [apply_sum] at hL
    simp only [subdivMap, LinearMap.coe_mk, AddHom.coe_mk] at hL
    have hval : (Pi.single (P b) (1 : K) : X → K) (P c) = (Pi.single b (1 : K) : Xt → K) c := by
      by_cases h : c = b
      · subst h; simp
      · have : P c ≠ P b := fun he => h (inj_below hP hcb le_rfl he)
        simp [Pi.single_apply, h, this]
    rw [← hval, ← hL]
    apply Finset.sum_bij_ne_zero (fun ρt _ _ => sdMap P hP.mono ρt)
    · intro ρt _ _; exact Finset.mem_univ _
    · intro ρ1 _ hne1 ρ2 _ hne2 heq
      have key : ∀ ρt : SD Xt,
          (if dim ρt = dim (carrier ρt) then (Pi.single b (1 : K) : Xt → K) (carrier ρt) else 0) *
            coefT hP A ρt c ≠ 0 → carrier ρt = b := by
        intro ρt hne
        by_contra hcar
        apply hne
        split_ifs
        · simp [Pi.single_apply, hcar]
        · rw [zero_mul]
      have h1 := key ρ1 hne1
      have h2 := key ρ2 hne2
      have e1 := eq_liftC hP b (sdMap P hP.mono ρ1) (by rw [carrier_sdMap hP, h1]) ρ1 rfl (le_of_eq h1)
      have e2 := eq_liftC hP b (sdMap P hP.mono ρ1) (by rw [carrier_sdMap hP, h1]) ρ2 heq.symm (le_of_eq h2)
      rw [e1, e2]
    · intro ρ _ hne
      have hcar : carrier ρ = P b := by
        by_contra hcar
        apply hne
        split_ifs
        · simp [Pi.single_apply, hcar]
        · rw [zero_mul]
      have hdim : dim ρ = dim (carrier ρ) := by
        by_contra hd
        apply hne
        rw [if_neg hd, zero_mul]
      have hA0 : A (Pi.single ρ 1) (P c) ≠ 0 := by
        intro h0; apply hne; rw [h0, mul_zero]
      set ρt := liftC hP b ρ (le_of_eq hcar) with hρt
      have hct : carrier ρt = b := carrier_liftC hP b ρ hcar
      have himg : sdMap P hP.mono ρt = ρ := sdMap_liftC hP b ρ (le_of_eq hcar)
      have hdt : dim ρt = dim (carrier ρt) := by
        rw [← dim_sdMap hP, himg, hdim, hcar, hct, hP.dim_eq]
      refine ⟨ρt, Finset.mem_univ _, ?_, himg⟩
      rw [if_pos hdt, hct, Pi.single_eq_same, one_mul]
      unfold coefT
      rw [hct, if_pos hcb, himg]
      exact hA0
    · intro ρt _ hne
      have hcar : carrier ρt = b := by
        by_contra hcar
        apply hne
        split_ifs
        · simp [Pi.single_apply, hcar]
        · rw [zero_mul]
      have hdim : dim ρt = dim (carrier ρt) := by
        by_contra hd
        apply hne
        rw [if_neg hd, zero_mul]
      have hd2 : dim (sdMap P hP.mono ρt) = dim (carrier (sdMap P hP.mono ρt)) := by
        rw [dim_sdMap hP, carrier_sdMap hP, hP.dim_eq]; exact hdim
      rw [if_pos hdim, if_pos hd2, hcar, carrier_sdMap hP, hcar, Pi.single_eq_same, Pi.single_eq_same]
      unfold coefT
      rw [hcar, if_pos hcb]
  · have hne : c ≠ b := fun h => hcb (le_of_eq h)
    rw [Pi.single_apply, if_neg hne]
    apply Finset.sum_eq_zero
    intro ρt _
    by_cases hcar : carrier ρt = b
    · unfold coefT
      rw [hcar, if_neg hcb, mul_zero]
    · split_ifs
      · simp [Pi.single_apply, hcar]
      · rw [zero_mul]

end coefs

end P53

open P53 in
theorem solution {Xt X : Type} [PartialOrder Xt] [Fintype Xt] [CellPoset Xt]
    [PartialOrder X] [Fintype X] [CellPoset X] (hX : IsRegularCellPoset X)
    {K : Type} [Field K] [Fintype K] [CharP K 2] (P : Xt → X) (hP : IsCovering P)
    (A : (SD X → K) →ₗ[K] (X → K)) (hA : IsApproxInverse A) :
    ∃ At : (SD Xt → K) →ₗ[K] (Xt → K), IsApproxInverse At ∧ CompatibleApprox P hP.mono A At :=
  ⟨mkAt hP A, ⟨At_chain hP A hA, At_carrier hP A hA, At_left hP A hA⟩,
    ⟨At_push hP A hA, At_transfer hP A hA⟩⟩
