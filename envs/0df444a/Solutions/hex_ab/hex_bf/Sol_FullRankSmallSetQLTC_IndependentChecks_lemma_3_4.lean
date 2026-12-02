-- Prove2me | solution 1 for FullRankSmallSetQLTC.IndependentChecks.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:11:44.258231+00:00
-- url     : https://prove2.me/submissions/c19718e4-0288-4932-a654-0622209fe6e0

import Mathlib
import Definitions.hex_17.hex_8b.Def_FullRankSmallSetQLTC_IndependentChecks_Graph

section
set_option autoImplicit false

namespace FullRankSmallSetQLTC.IndependentChecks.Dev.L34

open MulAction Matrix

theorem out_rel {G X : Type*} [Group G] [MulAction G X] (e : X) :
    ∃ h : G, h • e = (Quotient.mk (orbitRel G X) e).out := by
  have := Quotient.mk_out (s := orbitRel G X) e
  have h2 : (Quotient.mk (orbitRel G X) e).out ∈ orbit G e := orbitRel_apply.1 this
  exact h2.imp fun h hh => hh

theorem mk_eq_iff {G X : Type*} [Group G] [MulAction G X] (a b : X) :
    Quotient.mk (orbitRel G X) a = Quotient.mk (orbitRel G X) b ↔ ∃ h : G, h • b = a := by
  rw [Quotient.eq]
  exact orbitRel_apply.trans mem_orbit_iff

open Classical in
theorem core {G E Z0 Z1 : Type*} [Group G] [MulAction G E] [MulAction G Z0] [MulAction G Z1]
    [Fintype E] (isEdge : E → Prop) (hinv : ∀ (g : G) e, isEdge (g • e) ↔ isEdge e)
    (src : E → Z0) (tgt : E → Z1) (hsrc : ∀ (g : G) e, src (g • e) = g • src e)
    (htgt : ∀ (g : G) e, tgt (g • e) = g • tgt e) (hfree : IsFreeAction G Z0) (z0 : Z0) (z1 : Z1) :
    edgeOrbitMatrix G isEdge src tgt (Quotient.mk (orbitRel G Z1) z1)
        (Quotient.mk (orbitRel G Z0) z0) =
      (Nat.card {e : E // isEdge e ∧ src e = z0 ∧
        Quotient.mk (orbitRel G Z1) (tgt e) = Quotient.mk (orbitRel G Z1) z1} : ZMod 2) := by
  unfold edgeOrbitMatrix
  simp only [Matrix.of_apply]
  congr 1
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  symm
  apply Finset.card_bij (fun e _ => Quotient.mk (orbitRel G E) e)
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    obtain ⟨h, hh⟩ := out_rel (G := G) e
    rw [← hh]
    refine ⟨(hinv h e).2 he.1, ?_, ?_⟩
    · rw [hsrc, mk_eq_iff]
      exact ⟨h, by rw [he.2.1]⟩
    · rw [htgt, mk_eq_iff]
      obtain ⟨h', hh'⟩ := (mk_eq_iff _ _).1 he.2.2
      exact ⟨h * h', by rw [mul_smul, hh']⟩
  · intro a ha b hb hab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    obtain ⟨h, hh⟩ := (mk_eq_iff _ _).1 hab
    have : h • z0 = z0 := by
      have := congrArg src hh
      rw [hsrc, hb.2.1, ha.2.1] at this
      exact this
    have h1 := hfree h z0 this
    subst h1
    simpa using hh.symm
  · intro o ho
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho
    obtain ⟨hadj, hs, ht⟩ := ho
    obtain ⟨h, hh⟩ := (mk_eq_iff _ _).1 hs
    refine ⟨h⁻¹ • o.out, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨(hinv _ _).2 hadj, ?_, ?_⟩
      · rw [hsrc, ← hh]; simp
      · rw [htgt, mk_eq_iff]
        obtain ⟨h', hh'⟩ := (mk_eq_iff _ _).1 ht
        exact ⟨h⁻¹ * h', by rw [mul_smul, hh']⟩
    · show Quotient.mk (orbitRel G E) (h⁻¹ • o.out) = o
      conv_rhs => rw [← Quotient.out_eq o]
      rw [mk_eq_iff]
      exact ⟨h⁻¹, rfl⟩


open Classical in
theorem core_tgt {G E Z0 Z1 : Type*} [Group G] [MulAction G E] [MulAction G Z0] [MulAction G Z1]
    [Fintype E] (isEdge : E → Prop) (hinv : ∀ (g : G) e, isEdge (g • e) ↔ isEdge e)
    (src : E → Z0) (tgt : E → Z1) (hsrc : ∀ (g : G) e, src (g • e) = g • src e)
    (htgt : ∀ (g : G) e, tgt (g • e) = g • tgt e) (hfree : IsFreeAction G Z1) (z0 : Z0) (z1 : Z1) :
    edgeOrbitMatrix G isEdge src tgt (Quotient.mk (orbitRel G Z1) z1)
        (Quotient.mk (orbitRel G Z0) z0) =
      (Nat.card {e : E // isEdge e ∧ tgt e = z1 ∧
        Quotient.mk (orbitRel G Z0) (src e) = Quotient.mk (orbitRel G Z0) z0} : ZMod 2) := by
  unfold edgeOrbitMatrix
  simp only [Matrix.of_apply]
  congr 1
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  symm
  apply Finset.card_bij (fun e _ => Quotient.mk (orbitRel G E) e)
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    obtain ⟨h, hh⟩ := out_rel (G := G) e
    rw [← hh]
    refine ⟨(hinv h e).2 he.1, ?_, ?_⟩
    · obtain ⟨h', hh'⟩ := (mk_eq_iff _ _).1 he.2.2
      rw [hsrc, mk_eq_iff]
      exact ⟨h * h', by rw [mul_smul, hh']⟩
    · rw [htgt, mk_eq_iff]
      exact ⟨h, by rw [he.2.1]⟩
  · intro a ha b hb hab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    obtain ⟨h, hh⟩ := (mk_eq_iff _ _).1 hab
    have : h • z1 = z1 := by
      have := congrArg tgt hh
      rw [htgt, hb.2.1, ha.2.1] at this
      exact this
    have h1 := hfree h z1 this
    subst h1
    simpa using hh.symm
  · intro o ho
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho
    obtain ⟨hadj, hs, ht⟩ := ho
    obtain ⟨h, hh⟩ := (mk_eq_iff _ _).1 ht
    refine ⟨h⁻¹ • o.out, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨(hinv _ _).2 hadj, ?_, ?_⟩
      · rw [htgt, ← hh]; simp
      · rw [hsrc, mk_eq_iff]
        obtain ⟨h', hh'⟩ := (mk_eq_iff _ _).1 hs
        exact ⟨h⁻¹ * h', by rw [mul_smul, hh']⟩
    · show Quotient.mk (orbitRel G E) (h⁻¹ • o.out) = o
      conv_rhs => rw [← Quotient.out_eq o]
      rw [mk_eq_iff]
      exact ⟨h⁻¹, rfl⟩


section Lift
variable {G : Type*} [Group G] {L R : Type*} [MulAction G L] [MulAction G R] [Fintype L] [Fintype R]
  (adj : L → R → Prop)

open Classical in
theorem lift_eq [DecidableRel adj] (hinv : IsInvariantRel G adj) (hR : IsFreeAction G R)
    (u : orbitRel.Quotient G L → ZMod 2) :
    (adjMatrix adj) *ᵥ (fun ℓ => u (Quotient.mk _ ℓ)) =
      fun r => ((orbitMatrix G adj) *ᵥ u) (Quotient.mk _ r) := by
  funext r
  simp only [Matrix.mulVec, dotProduct]
  have hent : ∀ ϑ : orbitRel.Quotient G L, orbitMatrix G adj (Quotient.mk _ r) ϑ =
      ((Finset.univ.filter fun ℓ => adj ℓ r ∧ (Quotient.mk (orbitRel G L) ℓ) = ϑ).card : ZMod 2) := by
    intro ϑ
    have h := core_tgt (G := G) (E := L × R) (Z0 := L) (Z1 := R)
      (fun e => adj e.1 e.2) (fun g e => hinv g e.1 e.2) Prod.fst Prod.snd
      (fun g e => rfl) (fun g e => rfl) hR ϑ.out r
    rw [Quotient.out_eq] at h
    unfold orbitMatrix
    refine h.trans ?_
    congr 1
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    apply Finset.card_bij (fun e _ => e.1)
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      obtain ⟨h1, h2, h3⟩ := he
      subst h2
      exact ⟨h1, h3⟩
    · intro a ha b hb hab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact Prod.ext hab (ha.2.1.trans hb.2.1.symm)
    · intro ℓ hℓ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hℓ
      exact ⟨(ℓ, r), by simpa using hℓ, rfl⟩
  simp only [hent]
  rw [← Finset.sum_fiberwise Finset.univ (fun ℓ => (Quotient.mk (orbitRel G L) ℓ))
    (fun ℓ => adjMatrix adj r ℓ * u (Quotient.mk (orbitRel G L) ℓ))]
  apply Finset.sum_congr rfl
  intro ϑ _
  rw [Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.1 hi).2])]
  rw [← Finset.sum_mul]
  congr 1
  rw [Finset.card_filter]
  push_cast
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro ℓ _
  by_cases h : Quotient.mk (orbitRel G L) ℓ = ϑ <;> by_cases h2 : adj ℓ r <;> simp [adjMatrix, h, h2]

end Lift


section Ker
variable {G : Type*} [Group G] {L R : Type*} [MulAction G L] [MulAction G R] [Fintype L] [Fintype R]
  (adj : L → R → Prop) [DecidableRel adj]

theorem mulVec_act (hinv : IsInvariantRel G adj) (g : G) (v : L → ZMod 2) (r : R) :
    ((adjMatrix adj) *ᵥ (fun ℓ => v (g⁻¹ • ℓ))) r = ((adjMatrix adj) *ᵥ v) (g⁻¹ • r) := by
  simp only [Matrix.mulVec, dotProduct, adjMatrix, Matrix.of_apply]
  rw [← Equiv.sum_comp (MulAction.toPerm g)]
  apply Finset.sum_congr rfl
  intro ℓ _
  have : adj (g • ℓ) r ↔ adj ℓ (g⁻¹ • r) := by
    rw [← hinv g⁻¹ (g • ℓ) r]; simp
  simp only [MulAction.toPerm_apply, inv_smul_smul]
  simp only [this]

/-- the action on the kernel -/
def kerAct (hinv : IsInvariantRel G adj) :
    MulAction G (LinearMap.ker (adjMatrix adj).mulVecLin) where
  smul g v := ⟨fun ℓ => v.1 (g⁻¹ • ℓ), by
    have hv : (adjMatrix adj) *ᵥ v.1 = 0 := v.2
    rw [LinearMap.mem_ker]
    show (adjMatrix adj) *ᵥ (fun ℓ => v.1 (g⁻¹ • ℓ)) = 0
    funext r
    rw [mulVec_act adj hinv, hv]; rfl⟩
  one_smul v := by
    apply Subtype.ext
    funext ℓ
    show v.1 ((1 : G)⁻¹ • ℓ) = v.1 ℓ
    simp
  mul_smul g h v := by
    apply Subtype.ext
    funext ℓ
    show v.1 ((g * h)⁻¹ • ℓ) = v.1 (h⁻¹ • g⁻¹ • ℓ)
    rw [_root_.mul_inv_rev, mul_smul]

open Classical in
theorem ker_zero_of_orbit_inj [Finite G] (hG : IsPGroup 2 G) (hinv : IsInvariantRel G adj)
    (hR : IsFreeAction G R) (hinj : Function.Injective (orbitMatrix G adj).mulVec)
    (v : L → ZMod 2) (hv : (adjMatrix adj) *ᵥ v = 0) : v = 0 := by
  by_contra hne
  letI : MulAction G (LinearMap.ker (adjMatrix adj).mulVecLin) := kerAct adj hinv
  have h2 : 2 ∣ Nat.card (LinearMap.ker (adjMatrix adj).mulVecLin) := by
    have hpos : 0 < Module.finrank (ZMod 2) (LinearMap.ker (adjMatrix adj).mulVecLin) := by
      rw [Module.finrank_pos_iff_exists_ne_zero]
      exact ⟨⟨v, hv⟩, fun h => hne (congrArg Subtype.val h)⟩
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2)]
    simp only [ZMod.card]
    exact dvd_pow_self 2 hpos.ne'
  have hfix : (0 : LinearMap.ker (adjMatrix adj).mulVecLin) ∈ fixedPoints G
      (LinearMap.ker (adjMatrix adj).mulVecLin) := by
    intro g
    apply Subtype.ext
    funext ℓ
    rfl
  obtain ⟨b, hb, hb0⟩ := hG.exists_fixed_point_of_prime_dvd_card_of_fixed_point
    (LinearMap.ker (adjMatrix adj).mulVecLin) h2 hfix
  have hbv : ∀ g : G, ∀ ℓ, b.1 (g⁻¹ • ℓ) = b.1 ℓ := by
    intro g ℓ
    have := congrArg (fun x => x.1 ℓ) (hb g)
    exact this
  let u : orbitRel.Quotient G L → ZMod 2 := fun ϑ => b.1 (Quotient.out ϑ)
  have hconst : b.1 = (fun ℓ => u (Quotient.mk (orbitRel G L) ℓ)) := by
    funext ℓ
    obtain ⟨h, hh⟩ := Dev.L34.out_rel (G := G) ℓ
    show b.1 ℓ = b.1 (Quotient.out (Quotient.mk (orbitRel G L) ℓ))
    rw [← hh]
    have := hbv h⁻¹ ℓ
    simpa using this.symm
  have hb' : (adjMatrix adj) *ᵥ b.1 = 0 := b.2
  rw [hconst, lift_eq adj hinv hR] at hb'
  have hu : (orbitMatrix G adj) *ᵥ u = 0 := by
    funext ϑ
    have := congrFun hb' (Quotient.out ϑ)
    simpa using this
  have hu0 : u = 0 :=
    hinj (by rw [hu]; simp)
  apply hb0
  apply Subtype.ext
  rw [hconst, hu0]
  rfl

end Ker


section Main
variable {G : Type*} [Group G] {L R : Type*} [MulAction G L] [MulAction G R] [Fintype L] [Fintype R]

open Classical in
theorem inj_iff [Finite G] (hG : IsPGroup 2 G) (adj : L → R → Prop) [DecidableRel adj]
    (hinv : IsInvariantRel G adj) (hR : IsFreeAction G R) :
    Function.Injective (adjMatrix adj).mulVec ↔ Function.Injective (orbitMatrix G adj).mulVec := by
  constructor
  · intro h u u' huu
    have h1 := lift_eq adj hinv hR u
    have h2 := lift_eq adj hinv hR u'
    have : (fun ℓ => u (Quotient.mk (orbitRel G L) ℓ)) = (fun ℓ => u' (Quotient.mk (orbitRel G L) ℓ)) := by
      apply h
      rw [h1, h2, huu]
    funext ϑ
    have := congrFun this (Quotient.out ϑ)
    simpa using this
  · intro h x y hxy
    have hz : (adjMatrix adj) *ᵥ (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
    exact sub_eq_zero.1 (ker_zero_of_orbit_inj adj hG hinv hR h _ hz)

theorem surj_iff_inj_transpose {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n (ZMod 2)) :
    Function.Surjective M.mulVec ↔ Function.Injective Mᵀ.mulVec := by
  constructor
  · intro hM
    have h1 : M.rank = Fintype.card m := by
      unfold Matrix.rank
      have : LinearMap.range M.mulVecLin = ⊤ := LinearMap.range_eq_top.2 hM
      rw [this, finrank_top]; simp
    have h2 : Mᵀ.rank = Fintype.card m := by rw [Matrix.rank_transpose, h1]
    unfold Matrix.rank at h2
    have h3 := LinearMap.finrank_range_add_finrank_ker Mᵀ.mulVecLin
    rw [h2] at h3
    simp only [Module.finrank_fintype_fun_eq_card] at h3
    have h4 : Module.finrank (ZMod 2) (LinearMap.ker Mᵀ.mulVecLin) = 0 := by omega
    have h5 : LinearMap.ker Mᵀ.mulVecLin = ⊥ := Submodule.finrank_eq_zero.1 h4
    exact LinearMap.ker_eq_bot.1 h5
  · intro h
    have h1 : Mᵀ.rank = Fintype.card m := by
      unfold Matrix.rank
      rw [LinearMap.finrank_range_of_inj (f := Mᵀ.mulVecLin) h]
      simp
    have h2 : M.rank = Fintype.card m := by rw [← Matrix.rank_transpose, h1]
    unfold Matrix.rank at h2
    have : LinearMap.range M.mulVecLin = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [h2]; simp)
    exact LinearMap.range_eq_top.1 this

open Classical in
theorem orbit_transpose (adj : L → R → Prop) (hinv : IsInvariantRel G adj) (hR : IsFreeAction G R) :
    orbitMatrix G (fun (r : R) (ℓ : L) => adj ℓ r) = (orbitMatrix G adj)ᵀ := by
  ext ϑ ρ
  rw [Matrix.transpose_apply]
  conv_lhs => rw [← Quotient.out_eq ϑ, ← Quotient.out_eq ρ]
  conv_rhs => rw [← Quotient.out_eq ϑ, ← Quotient.out_eq ρ]
  unfold orbitMatrix
  rw [core (G := G) (E := R × L) (Z0 := R) (Z1 := L)
    (fun e => adj e.2 e.1) (fun g e => hinv g e.2 e.1) Prod.fst Prod.snd
    (fun g e => rfl) (fun g e => rfl) hR,
    core_tgt (G := G) (E := L × R) (Z0 := L) (Z1 := R)
    (fun e => adj e.1 e.2) (fun g e => hinv g e.1 e.2) Prod.fst Prod.snd
    (fun g e => rfl) (fun g e => rfl) hR]
  congr 1
  exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.prodComm R L) (fun e => Iff.rfl))

end Main

end FullRankSmallSetQLTC.IndependentChecks.Dev.L34

namespace FullRankSmallSetQLTC.IndependentChecks

open MulAction Matrix
open Classical in
theorem chk_lemma_3_4 {G L R : Type*} [Group G] [Finite G] (hG : IsPGroup 2 G)
    [MulAction G L] [MulAction G R] [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (adj : L → R → Prop) [DecidableRel adj]
    (hL : IsFreeAction G L) (hR : IsFreeAction G R) (hinv : IsInvariantRel G adj) :
    (Function.Injective (adjMatrix adj).mulVec ↔
        Function.Injective (orbitMatrix G adj).mulVec) ∧
    (Function.Surjective (adjMatrix adj).mulVec ↔
        Function.Surjective (orbitMatrix G adj).mulVec) := by
  refine ⟨Dev.L34.inj_iff hG adj hinv hR, ?_⟩
  have hinv' : IsInvariantRel G (fun (r : R) (ℓ : L) => adj ℓ r) :=
    fun g r ℓ => hinv g ℓ r
  have hAT : adjMatrix (L := R) (R := L) (fun (r : R) (ℓ : L) => adj ℓ r) = (adjMatrix adj)ᵀ := by
    ext ℓ r
    simp [adjMatrix]
  rw [Dev.L34.surj_iff_inj_transpose, Dev.L34.surj_iff_inj_transpose, ← hAT,
    ← Dev.L34.orbit_transpose adj hinv hR]
  exact Dev.L34.inj_iff hG (fun (r : R) (ℓ : L) => adj ℓ r) hinv' hL

end FullRankSmallSetQLTC.IndependentChecks
end

theorem solution : type_of% @FullRankSmallSetQLTC.IndependentChecks.chk_lemma_3_4 := @FullRankSmallSetQLTC.IndependentChecks.chk_lemma_3_4
