-- Prove2me | solution 1 for OpCharQT.lemma_15
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:17:20.800961+00:00
-- url     : https://prove2.me/submissions/8e797298-186a-4ae0-88ab-2b904fbebdf4

import Mathlib

set_option autoImplicit false

namespace P2M_4b18f9e6

open Module

universe u v

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {G : Type*} [Group G] [Fintype G]

section Res

variable {V : Type*} [AddCommGroup V] [Module 𝕜 V]

/-- invariant subspaces -/
abbrev Inv (ρ : Representation 𝕜 G V) (p : Submodule 𝕜 V) : Prop :=
  ∀ g : G, ∀ v ∈ p, ρ g v ∈ p

/-- restriction of a representation to an invariant subspace -/
def res (ρ : Representation 𝕜 G V) (p : Submodule 𝕜 V) (hp : Inv ρ p) :
    Representation 𝕜 G p where
  toFun g := (ρ g).restrict (hp g)
  map_one' := by ext; simp
  map_mul' x y := by ext; simp

lemma trace_split [FiniteDimensional 𝕜 V] (f : V →ₗ[𝕜] V) (p q : Submodule 𝕜 V)
    (h : IsCompl p q) (hp : ∀ v ∈ p, f v ∈ p) (hq : ∀ v ∈ q, f v ∈ q) :
    LinearMap.trace 𝕜 V f =
      LinearMap.trace 𝕜 p (f.restrict hp) + LinearMap.trace 𝕜 q (f.restrict hq) := by
  have hf : f = (Submodule.prodEquivOfIsCompl p q h).conj
      (LinearMap.prodMap (f.restrict hp) (f.restrict hq)) := by
    apply LinearMap.ext
    intro v
    obtain ⟨⟨a, b⟩, rfl⟩ := (Submodule.prodEquivOfIsCompl p q h).surjective v
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      LinearMap.prodMap_apply, Submodule.coe_prodEquivOfIsCompl',
      Submodule.coe_prodEquivOfIsCompl', map_add]
    rfl
  conv_lhs => rw [hf]
  rw [LinearMap.trace_conj', LinearMap.trace_prodMap']

lemma char_split [FiniteDimensional 𝕜 V] (ρ : Representation 𝕜 G V) (p q : Submodule 𝕜 V)
    (hp : Inv ρ p) (hq : Inv ρ q) (h : IsCompl p q) (g : G) :
    ρ.character g = (res ρ p hp).character g + (res ρ q hq).character g :=
  trace_split (ρ g) p q h (hp g) (hq g)

/-- Maschke: invariant complements exist. -/
lemma exists_inv_compl [FiniteDimensional 𝕜 V] (ρ : Representation 𝕜 G V)
    (p : Submodule 𝕜 V) (hp : Inv ρ p) :
    ∃ q : Submodule 𝕜 V, Inv ρ q ∧ IsCompl p q := by
  obtain ⟨q0, hq0⟩ := Submodule.exists_isCompl p
  obtain ⟨π, hπdef⟩ : ∃ π : V →ₗ[𝕜] V, π = p.subtype ∘ₗ p.projectionOnto q0 hq0 := ⟨_, rfl⟩
  obtain ⟨P, hPdef⟩ : ∃ P : V →ₗ[𝕜] V,
      P = (Fintype.card G : 𝕜)⁻¹ • ∑ g : G, ρ g⁻¹ ∘ₗ π ∘ₗ ρ g := ⟨_, rfl⟩
  have hπp : ∀ v, π v ∈ p := by
    intro v
    rw [hπdef]
    exact (p.projectionOnto q0 hq0 v).2
  have hπid : ∀ v ∈ p, π v = v := by
    intro v hv
    rw [hπdef, LinearMap.comp_apply, Submodule.projectionOnto_apply_of_mem_left hq0 hv]
    rfl
  have hPapp : ∀ v, P v = (Fintype.card G : 𝕜)⁻¹ • ∑ g : G, ρ g⁻¹ (π (ρ g v)) := by
    intro v
    rw [hPdef]
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply]
  have hPp : ∀ v, P v ∈ p := by
    intro v
    rw [hPapp]
    exact p.smul_mem _ (p.sum_mem fun g _ => hp g⁻¹ _ (hπp _))
  have hPid : ∀ v ∈ p, P v = v := by
    intro v hv
    rw [hPapp]
    have h1 : ∀ g : G, ρ g⁻¹ (π (ρ g v)) = v := by
      intro g
      rw [hπid _ (hp g v hv), ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
        Module.End.one_apply]
    simp only [h1, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul 𝕜, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]
  have hPcomm : ∀ h : G, ∀ v, P (ρ h v) = ρ h (P v) := by
    intro h v
    rw [hPapp, hPapp, map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulRight h) _ _ (fun g => ?_)
    simp only [Equiv.coe_mulRight]
    have e1 : ρ g (ρ h v) = ρ (g * h) v := by rw [map_mul, Module.End.mul_apply]
    have e2 : ∀ w, ρ h (ρ (g * h)⁻¹ w) = ρ g⁻¹ w := by
      intro w
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_rev, ← mul_assoc, mul_inv_cancel,
        one_mul]
    rw [e1, e2]
  refine ⟨LinearMap.ker P, ?_, LinearMap.IsProj.isCompl ⟨hPp, hPid⟩⟩
  intro g v hv
  rw [LinearMap.mem_ker] at hv ⊢
  rw [hPcomm, hv, map_zero]

/-- a nonzero invariant subspace of minimal dimension -/
lemma exists_min_inv [FiniteDimensional 𝕜 V] [Nontrivial V] (ρ : Representation 𝕜 G V) :
    ∃ p : Submodule 𝕜 V, Inv ρ p ∧ p ≠ ⊥ ∧
      ∀ r : Submodule 𝕜 V, Inv ρ r → r ≠ ⊥ → r ≤ p → r = p := by
  classical
  have hex : ∃ n, ∃ p : Submodule 𝕜 V, Inv ρ p ∧ p ≠ ⊥ ∧ finrank 𝕜 p = n :=
    ⟨_, ⊤, fun _ _ _ => Submodule.mem_top, top_ne_bot, rfl⟩
  obtain ⟨p, hp, hp0, hpn⟩ := Nat.find_spec hex
  refine ⟨p, hp, hp0, fun r hr hr0 hrp => ?_⟩
  have : Nat.find hex ≤ finrank 𝕜 r := Nat.find_min' hex ⟨r, hr, hr0, rfl⟩
  exact Submodule.eq_of_le_of_finrank_le hrp (by omega)

variable {W : Type*} [AddCommGroup W] [Module 𝕜 W]

/-- Schur: a nonzero map out of a minimal invariant subspace is injective. -/
lemma inj_of_min (ρ : Representation 𝕜 G V) (σ : Representation 𝕜 G W)
    (p : Submodule 𝕜 V) (hp : Inv ρ p)
    (hmin : ∀ r : Submodule 𝕜 V, Inv ρ r → r ≠ ⊥ → r ≤ p → r = p)
    (f : Representation.IntertwiningMap (res ρ p hp) σ) (hf : f ≠ 0) :
    Function.Injective f := by
  have hr : Inv ρ ((LinearMap.ker f.toLinearMap).map p.subtype) := by
    intro g v hv
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hv
    refine Submodule.mem_map.mpr ⟨res ρ p hp g x, ?_, rfl⟩
    rw [LinearMap.mem_ker] at hx ⊢
    rw [Representation.IntertwiningMap.toLinearMap_apply,
      Representation.IntertwiningMap.isIntertwining _ _ f,
      ← Representation.IntertwiningMap.toLinearMap_apply, hx, map_zero]
  have hrp : (LinearMap.ker f.toLinearMap).map p.subtype ≤ p := by
    intro v hv
    obtain ⟨x, _, rfl⟩ := Submodule.mem_map.mp hv
    exact x.2
  by_cases hr0 : (LinearMap.ker f.toLinearMap).map p.subtype = ⊥
  · intro x y hxy
    have hx : x - y ∈ LinearMap.ker f.toLinearMap := by
      rw [LinearMap.mem_ker, map_sub, Representation.IntertwiningMap.toLinearMap_apply,
        Representation.IntertwiningMap.toLinearMap_apply, hxy, sub_self]
    have hmem : ((x - y : p) : V) ∈ (LinearMap.ker f.toLinearMap).map p.subtype :=
      Submodule.mem_map.mpr ⟨x - y, hx, rfl⟩
    rw [hr0, Submodule.mem_bot, Submodule.coe_eq_zero] at hmem
    exact sub_eq_zero.mp hmem
  · exfalso
    apply hf
    have hrp' := hmin _ hr hr0 hrp
    refine Representation.IntertwiningMap.ext (LinearMap.ext fun x => ?_)
    have hx : (x : V) ∈ (LinearMap.ker f.toLinearMap).map p.subtype := by
      rw [hrp']
      exact x.2
    obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp hx
    have hyx' : y = x := Subtype.ext hyx
    subst hyx'
    exact LinearMap.mem_ker.mp hy

/-- the linear equivalence assembled from two pieces of complementary decompositions -/
noncomputable def asmE (p p' : Submodule 𝕜 V) (hV : IsCompl p p') (q q' : Submodule 𝕜 W)
    (hW : IsCompl q q') (e1 : p ≃ₗ[𝕜] q) (e2 : p' ≃ₗ[𝕜] q') : V ≃ₗ[𝕜] W :=
  (Submodule.prodEquivOfIsCompl p p' hV).symm ≪≫ₗ (e1.prodCongr e2) ≪≫ₗ
    Submodule.prodEquivOfIsCompl q q' hW

lemma asmE_apply (p p' : Submodule 𝕜 V) (hV : IsCompl p p') (q q' : Submodule 𝕜 W)
    (hW : IsCompl q q') (e1 : p ≃ₗ[𝕜] q) (e2 : p' ≃ₗ[𝕜] q') (a : p) (b : p') :
    asmE p p' hV q q' hW e1 e2 ((a : V) + (b : V)) = (e1 a : W) + (e2 b : W) := by
  have h0 : (a : V) + (b : V) = Submodule.prodEquivOfIsCompl p p' hV (a, b) :=
    (Submodule.coe_prodEquivOfIsCompl' p p' hV (a, b)).symm
  rw [asmE, LinearEquiv.trans_apply, LinearEquiv.trans_apply, h0,
    LinearEquiv.symm_apply_apply, LinearEquiv.prodCongr_apply,
    Submodule.coe_prodEquivOfIsCompl']

lemma assemble (ρ : Representation 𝕜 G V) (σ : Representation 𝕜 G W)
    (p p' : Submodule 𝕜 V) (hp : Inv ρ p) (hp' : Inv ρ p') (hV : IsCompl p p')
    (q q' : Submodule 𝕜 W) (hq : Inv σ q) (hq' : Inv σ q') (hW : IsCompl q q')
    (e1 : (res ρ p hp).Equiv (res σ q hq)) (e2 : (res ρ p' hp').Equiv (res σ q' hq')) :
    Nonempty (ρ.Equiv σ) := by
  refine ⟨Representation.Equiv.mk (asmE p p' hV q q' hW e1.toLinearEquiv e2.toLinearEquiv)
    fun g => LinearMap.ext fun v => ?_⟩
  obtain ⟨⟨a, b⟩, rfl⟩ := (Submodule.prodEquivOfIsCompl p p' hV).surjective v
  show asmE p p' hV q q' hW e1.toLinearEquiv e2.toLinearEquiv (ρ g ((a : V) + (b : V))) =
    σ g (asmE p p' hV q q' hW e1.toLinearEquiv e2.toLinearEquiv ((a : V) + (b : V)))
  rw [map_add (ρ g)]
  have ha : ρ g (a : V) = ((res ρ p hp g a : p) : V) := rfl
  have hb : ρ g (b : V) = ((res ρ p' hp' g b : p') : V) := rfl
  rw [ha, hb, asmE_apply, asmE_apply, map_add (σ g)]
  congr 1
  · exact congrArg Subtype.val
      (Representation.IntertwiningMap.isIntertwining _ _ e1.toIntertwiningMap g a)
  · exact congrArg Subtype.val
      (Representation.IntertwiningMap.isIntertwining _ _ e2.toIntertwiningMap g b)

variable [FiniteDimensional 𝕜 V] [FiniteDimensional 𝕜 W]

lemma exists_ne_zero_hom [Invertible (Nat.card G : 𝕜)]
    (ρ : Representation 𝕜 G V) (σ : Representation 𝕜 G W) (hχ : ρ.character = σ.character)
    (p : Submodule 𝕜 V) (hp : Inv ρ p) (hp0 : p ≠ ⊥) :
    ∃ f : Representation.IntertwiningMap (res ρ p hp) σ, f ≠ 0 := by
  have h1 := Representation.card_inv_mul_sum_char_mul_char_eq_finrank (res ρ p hp) ρ
  have h2 := Representation.card_inv_mul_sum_char_mul_char_eq_finrank (res ρ p hp) σ
  rw [hχ, h2] at h1
  have h3 : finrank 𝕜 (Representation.IntertwiningMap (res ρ p hp) σ) =
      finrank 𝕜 (Representation.IntertwiningMap (res ρ p hp) ρ) := by exact_mod_cast h1
  have hι : (⟨p.subtype, fun g => LinearMap.ext fun x => rfl⟩ :
      Representation.IntertwiningMap (res ρ p hp) ρ) ≠ 0 := by
    intro h
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff p).mp hp0
    apply hx0
    have := congrArg (fun f : Representation.IntertwiningMap (res ρ p hp) ρ => f ⟨x, hx⟩) h
    exact this
  have : FiniteDimensional 𝕜 (Representation.IntertwiningMap (res ρ p hp) ρ) :=
    Module.Finite.equiv (Representation.invariantsEquivIntertwiningMap _ _)
  have : FiniteDimensional 𝕜 (Representation.IntertwiningMap (res ρ p hp) σ) :=
    Module.Finite.equiv (Representation.invariantsEquivIntertwiningMap _ _)
  have hpos : 0 < finrank 𝕜 (Representation.IntertwiningMap (res ρ p hp) ρ) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨_, hι⟩
  rw [← h3] at hpos
  exact Module.finrank_pos_iff_exists_ne_zero.mp hpos

end Res

/-- Characters determine representations (char 0). -/
theorem charDet [Invertible (Nat.card G : 𝕜)] : ∀ (n : ℕ) {V : Type u} [AddCommGroup V]
    [Module 𝕜 V] [FiniteDimensional 𝕜 V] (ρ : Representation 𝕜 G V) {W : Type v}
    [AddCommGroup W] [Module 𝕜 W] [FiniteDimensional 𝕜 W] (σ : Representation 𝕜 G W),
    finrank 𝕜 V = n → ρ.character = σ.character → Nonempty (ρ.Equiv σ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ _ ρ W _ _ _ σ hn hχ
  have hdim : finrank 𝕜 V = finrank 𝕜 W := by
    have := congrFun hχ 1
    rw [Representation.char_one, Representation.char_one] at this
    exact_mod_cast this
  by_cases hV : finrank 𝕜 V = 0
  · have hW : finrank 𝕜 W = 0 := hdim ▸ hV
    have : Subsingleton V := Module.finrank_zero_iff.mp hV
    have : Subsingleton W := Module.finrank_zero_iff.mp hW
    exact ⟨Representation.Equiv.mk (LinearEquiv.ofFinrankEq V W hdim)
      fun g => LinearMap.ext fun v => Subsingleton.elim _ _⟩
  · have : Nontrivial V := Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero hV)
    obtain ⟨p, hp, hp0, hmin⟩ := exists_min_inv ρ
    obtain ⟨f, hf⟩ := exists_ne_zero_hom ρ σ hχ p hp hp0
    have hfi := inj_of_min ρ σ p hp hmin f hf
    have hq : Inv σ (LinearMap.range f.toLinearMap) := by
      intro g w hw
      obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hw
      exact LinearMap.mem_range.mpr
        ⟨res ρ p hp g x, Representation.IntertwiningMap.isIntertwining _ _ f g x⟩
    have hfi' : Function.Injective f.toLinearMap := hfi
    have e1 : (res ρ p hp).Equiv (res σ (LinearMap.range f.toLinearMap) hq) :=
      Representation.Equiv.mk (LinearEquiv.ofInjective f.toLinearMap hfi')
        (fun g => LinearMap.ext fun x =>
          Subtype.ext (Representation.IntertwiningMap.isIntertwining _ _ f g x))
    obtain ⟨p', hp', hpp'⟩ := exists_inv_compl ρ p hp
    obtain ⟨q', hq', hqq'⟩ := exists_inv_compl σ (LinearMap.range f.toLinearMap) hq
    have hχp' : (res ρ p' hp').character = (res σ q' hq').character := by
      funext g
      have h1 := char_split ρ p p' hp hp' hpp' g
      have h2 := char_split σ (LinearMap.range f.toLinearMap) q' hq hq' hqq' g
      have h3 := congrFun (Representation.char_iso e1) g
      have h4 := congrFun hχ g
      linear_combination -h1 + h2 - h3 + h4
    have hlt : finrank 𝕜 p' < n := by
      have hsum := Submodule.finrank_add_eq_of_isCompl hpp'
      have hp1 : finrank 𝕜 p ≠ 0 := fun h => hp0 (Submodule.finrank_eq_zero.mp h)
      omega
    obtain ⟨e2⟩ := ih _ hlt (res ρ p' hp') (res σ q' hq') rfl hχp'
    exact assemble ρ σ p p' hp hp' hpp' (LinearMap.range f.toLinearMap) q' hq hq' hqq' e1 e2

open scoped Classical in
/-- character of the left regular representation -/
lemma char_reg (g : G) : (Representation.leftRegular 𝕜 G).character g =
    if g = 1 then (Fintype.card G : 𝕜) else 0 := by
  have key : ∀ i : G, (MonoidAlgebra.basis G 𝕜).repr
      (Representation.leftRegular 𝕜 G g (MonoidAlgebra.basis G 𝕜 i)) i =
      if g = 1 then 1 else 0 := by
    intro i
    rw [MonoidAlgebra.basis_apply, Representation.ofMulAction_single, smul_eq_mul,
      ← MonoidAlgebra.basis_apply, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases hg : g = 1
    · simp [hg]
    · rw [if_neg (fun h => hg (mul_right_cancel (h.trans (one_mul i).symm))), if_neg hg]
  unfold Representation.character
  rw [LinearMap.trace_eq_matrix_trace 𝕜 (MonoidAlgebra.basis G 𝕜), Matrix.trace]
  simp only [Matrix.diag, LinearMap.toMatrix_apply, key]
  split_ifs <;> simp

lemma sum_char_reg :
    ∑ g : G, (Representation.leftRegular 𝕜 G).character g = Fintype.card G := by
  rw [Finset.sum_eq_single (1 : G)]
  · rw [char_reg, if_pos rfl]
  · intro b _ hb
    rw [char_reg, if_neg hb]
  · intro h
    exact absurd (Finset.mem_univ 1) h

end P2M_4b18f9e6

open P2M_4b18f9e6

theorem solution {𝕜 : Type*} [RCLike 𝕜] {G : Type*} [Group G] [Fintype G]
    {V : Type*} [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
    (φ : Representation 𝕜 G V) :
    Nonempty (Representation.Equiv φ (Representation.leftRegular 𝕜 G)) ↔
      (Fintype.card G ≤ Module.finrank 𝕜 V ∧ Module.finrank 𝕜 φ.invariants = 1 ∧
        ∀ g : G, RCLike.im (LinearMap.trace 𝕜 V (φ g)) = 0 ∧
          0 ≤ RCLike.re (LinearMap.trace 𝕜 V (φ g))) := by
  classical
  have hc0 : (Fintype.card G : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcard : (Nat.card G : 𝕜) ≠ 0 := by
    rw [Nat.card_eq_fintype_card]
    exact hc0
  letI : Invertible (Nat.card G : 𝕜) := invertibleOfNonzero hcard
  have hchar : ∀ g, φ.character g = LinearMap.trace 𝕜 V (φ g) := fun g => rfl
  have havg := Representation.card_inv_mul_sum_char_eq_finrank φ
  rw [Nat.card_eq_fintype_card] at havg
  constructor
  · rintro ⟨e⟩
    have hχ := Representation.char_iso e
    have hdim : Module.finrank 𝕜 V = Fintype.card G := by
      rw [e.toLinearEquiv.finrank_eq, Module.finrank_eq_card_basis (MonoidAlgebra.basis G 𝕜)]
    refine ⟨hdim.ge, ?_, fun g => ?_⟩
    · rw [hχ, sum_char_reg, inv_mul_cancel₀ hc0] at havg
      exact_mod_cast havg.symm
    · rw [← hchar, hχ, char_reg]
      split_ifs <;> simp
  · rintro ⟨hdim, hinv, htr⟩
    have hsum : ∑ g, φ.character g = Fintype.card G := by
      rw [hinv, Nat.cast_one] at havg
      calc ∑ g, φ.character g
          = (Fintype.card G : 𝕜) * ((Fintype.card G : 𝕜)⁻¹ * ∑ g, φ.character g) := by
            rw [← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
        _ = Fintype.card G := by rw [havg, mul_one]
    have hre_sum : RCLike.re (∑ g, φ.character g) = ∑ g, RCLike.re (φ.character g) :=
      map_sum _ _ _
    have hre : ∑ g, RCLike.re (φ.character g) = Fintype.card G := by
      rw [← hre_sum, hsum]
      simp
    have h1 : RCLike.re (φ.character 1) = Module.finrank 𝕜 V := by
      rw [Representation.char_one]
      simp
    have hsplit : RCLike.re (φ.character 1) +
        ∑ g ∈ Finset.univ.erase (1 : G), RCLike.re (φ.character g) =
          ∑ g, RCLike.re (φ.character g) :=
      Finset.add_sum_erase _ (fun g => RCLike.re (φ.character g)) (Finset.mem_univ 1)
    have hnn : ∀ g ∈ Finset.univ.erase (1 : G), 0 ≤ RCLike.re (φ.character g) :=
      fun g _ => (htr g).2
    have hs0 : 0 ≤ ∑ g ∈ Finset.univ.erase (1 : G), RCLike.re (φ.character g) :=
      Finset.sum_nonneg hnn
    have hdimR : (Fintype.card G : ℝ) ≤ Module.finrank 𝕜 V := by exact_mod_cast hdim
    have hzero : ∑ g ∈ Finset.univ.erase (1 : G), RCLike.re (φ.character g) = 0 := by
      linarith
    have hzero' := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero
    have hdimeq : Module.finrank 𝕜 V = Fintype.card G := by
      have : (Module.finrank 𝕜 V : ℝ) = Fintype.card G := by linarith
      exact_mod_cast this
    have hχ : φ.character = (Representation.leftRegular 𝕜 G).character := by
      funext g
      rw [char_reg]
      split_ifs with hg
      · rw [hg, Representation.char_one, hdimeq]
      · apply RCLike.ext
        · rw [hzero' g (Finset.mem_erase.mpr ⟨hg, Finset.mem_univ g⟩)]
          simp
        · rw [hchar, (htr g).1]
          simp
    exact charDet _ φ (Representation.leftRegular 𝕜 G) rfl hχ
