-- Prove2me | solution 1 for SymCircMM.lemma_4_3_isotypic_pairing
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T01:25:10.672876+00:00
-- url     : https://prove2.me/submissions/5ea5d637-1a07-44ad-907e-03698ea8caa8

import Mathlib
import Definitions.hex_d6.hex_3d.Def_SymCircMM_permRep

section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymCircMM.Dev.Lem43

open SymCircMM

section General

variable {G k V W : Type*} [Group G] [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W]

theorem equiv_apply {ρ : Representation k G V} {σ : Representation k G W}
    (φ : ρ.Equiv σ) (g : G) (v : V) : φ (ρ g v) = σ g (φ v) :=
  Representation.IntertwiningMap.isIntertwining _ _ φ.toIntertwiningMap g v

/-- Duals of equivalent representations are equivalent. -/
noncomputable def dualEquiv {ρ : Representation k G V} {σ : Representation k G W}
    (φ : ρ.Equiv σ) : σ.dual.Equiv ρ.dual :=
  Representation.Equiv.mk φ.toLinearEquiv.dualMap (by
    intro g
    ext f v
    have := equiv_apply φ g⁻¹ v
    simp [Representation.dual_apply, Module.Dual.transpose_apply, this])

/-- Double dual. -/
noncomputable def doubleDual [FiniteDimensional k V] (ρ : Representation k G V) :
    ρ.Equiv ρ.dual.dual :=
  Representation.Equiv.mk (Module.evalEquiv k V) (by
    intro g
    ext v f
    simp [Representation.dual_apply, Module.Dual.transpose_apply])

theorem irred_of_equiv {ρ : Representation k G V} {σ : Representation k G W}
    (φ : ρ.Equiv σ) (h : ρ.IsIrreducible) : σ.IsIrreducible := by
  have := h
  have key : ∀ S : Subrepresentation σ, S = ⊥ ∨ S = ⊤ := by
    intro S
    let T : Subrepresentation ρ :=
      { toSubmodule := S.toSubmodule.comap φ.toLinearEquiv.toLinearMap
        apply_mem_toSubmodule := by
          intro g v hv
          have h2 := equiv_apply φ g v
          simp only [Submodule.mem_comap] at hv ⊢
          show φ (ρ g v) ∈ S.toSubmodule
          rw [h2]
          exact S.apply_mem_toSubmodule g hv }
    rcases IsSimpleOrder.eq_bot_or_eq_top T with h1 | h1
    · left
      apply Subrepresentation.toSubmodule_injective
      have h3 : T.toSubmodule = ⊥ := by rw [h1]; rfl
      change S.toSubmodule.comap φ.toLinearEquiv.toLinearMap = ⊥ at h3
      rw [← Submodule.map_comap_eq_of_surjective φ.toLinearEquiv.surjective S.toSubmodule]
      change Submodule.map φ.toLinearEquiv.toLinearMap _ = ⊥
      rw [h3]; simp
    · right
      apply Subrepresentation.toSubmodule_injective
      have h3 : T.toSubmodule = ⊤ := by rw [h1]; rfl
      change S.toSubmodule.comap φ.toLinearEquiv.toLinearMap = ⊤ at h3
      rw [← Submodule.map_comap_eq_of_surjective φ.toLinearEquiv.surjective S.toSubmodule]
      change Submodule.map φ.toLinearEquiv.toLinearMap _ = ⊤
      rw [h3, Submodule.map_top]
      exact LinearMap.range_eq_top.2 φ.toLinearEquiv.surjective
  refine { exists_pair_ne := ?_, eq_bot_or_eq_top := key }
  have hn : (⊥ : Subrepresentation ρ) ≠ ⊤ := bot_ne_top
  by_contra hcon
  push Not at hcon
  apply hn
  apply Subrepresentation.toSubmodule_injective
  ext v
  have h0 : (⊥ : Subrepresentation σ) = ⊤ := hcon _ _
  have : φ v ∈ (⊤ : Subrepresentation σ).toSubmodule := trivial
  rw [← h0] at this
  have h5 : φ v = 0 := this
  have : v = 0 := by simpa using (φ.toLinearEquiv.map_eq_zero_iff).1 h5
  simp [this]


theorem dual_irred [FiniteDimensional k V] {ρ : Representation k G V} (h : ρ.IsIrreducible) :
    ρ.dual.IsIrreducible := by
  have := h
  have hnt : Nontrivial V := by
    by_contra hcon
    rw [not_nontrivial_iff_subsingleton] at hcon
    apply (bot_ne_top : (⊥ : Subrepresentation ρ) ≠ ⊤)
    apply Subrepresentation.toSubmodule_injective
    exact Subsingleton.elim _ _
  have key : ∀ S : Subrepresentation ρ.dual, S = ⊥ ∨ S = ⊤ := by
    intro S
    let T : Subrepresentation ρ :=
      { toSubmodule := S.toSubmodule.dualCoannihilator
        apply_mem_toSubmodule := by
          intro g v hv
          rw [Submodule.mem_dualCoannihilator] at hv ⊢
          intro f hf
          have := hv _ (S.apply_mem_toSubmodule g⁻¹ hf)
          simpa [Representation.dual_apply, Module.Dual.transpose_apply] using this }
    rcases IsSimpleOrder.eq_bot_or_eq_top T with h1 | h1
    · right
      have h3 : S.toSubmodule.dualCoannihilator = ⊥ := by
        have : T.toSubmodule = ⊥ := by rw [h1]; rfl
        exact this
      apply Subrepresentation.toSubmodule_injective
      rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := S.toSubmodule), h3]
      simp only [Submodule.dualAnnihilator_bot]
      rfl
    · left
      have h3 : S.toSubmodule.dualCoannihilator = ⊤ := by
        have : T.toSubmodule = ⊤ := by rw [h1]; rfl
        exact this
      apply Subrepresentation.toSubmodule_injective
      ext f
      show f ∈ S.toSubmodule ↔ f ∈ (⊥ : Submodule k _)
      rw [Submodule.mem_bot]
      constructor
      · intro hf
        ext v
        have : v ∈ S.toSubmodule.dualCoannihilator := by rw [h3]; trivial
        exact (Submodule.mem_dualCoannihilator _).1 this f hf
      · rintro rfl; exact S.toSubmodule.zero_mem
  refine { exists_pair_ne := ?_, eq_bot_or_eq_top := key }
  obtain ⟨a, ha⟩ := exists_ne (0 : V)
  by_contra hcon
  push Not at hcon
  have h0 : (⊥ : Subrepresentation ρ.dual) = ⊤ := hcon _ _
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero k ha
  have hfm : f ∈ (⊤ : Subrepresentation ρ.dual).toSubmodule := trivial
  rw [← h0] at hfm
  apply hf
  have : f = 0 := hfm
  rw [this]; rfl



theorem irred_of_atom {ρ : Representation k G V} (Z : Subrepresentation ρ) (hZ : IsAtom Z) :
    Z.toRepresentation.IsIrreducible := by
  have key : ∀ S : Subrepresentation Z.toRepresentation, S = ⊥ ∨ S = ⊤ := by
    intro S
    let S' : Subrepresentation ρ :=
      { toSubmodule := S.toSubmodule.map Z.toSubmodule.subtype
        apply_mem_toSubmodule := by
          rintro g _ ⟨v, hv, rfl⟩
          exact ⟨Z.toRepresentation g v, S.apply_mem_toSubmodule g hv, rfl⟩ }
    have hle : S' ≤ Z := by
      rintro _ ⟨v, _, rfl⟩
      exact v.2
    rcases hZ.le_iff.1 hle with h1 | h1
    · left
      apply Subrepresentation.toSubmodule_injective
      have : S.toSubmodule.map Z.toSubmodule.subtype = ⊥ := by
        have := congrArg Subrepresentation.toSubmodule h1
        exact this
      apply Submodule.map_injective_of_injective Z.toSubmodule.injective_subtype
      rw [this]
      exact (Submodule.map_bot _).symm
    · right
      apply Subrepresentation.toSubmodule_injective
      have : S.toSubmodule.map Z.toSubmodule.subtype = Z.toSubmodule :=
        congrArg Subrepresentation.toSubmodule h1
      apply Submodule.map_injective_of_injective Z.toSubmodule.injective_subtype
      rw [this]
      exact (Submodule.map_subtype_top Z.toSubmodule).symm
  refine { exists_pair_ne := ⟨⊥, ⊤, ?_⟩, eq_bot_or_eq_top := key }
  intro hbt
  apply hZ.1
  apply Subrepresentation.toSubmodule_injective
  show Z.toSubmodule = ⊥
  rw [eq_bot_iff]
  intro z hz
  have : (⟨z, hz⟩ : Z.toSubmodule) ∈ (⊤ : Subrepresentation Z.toRepresentation).toSubmodule := trivial
  rw [← hbt] at this
  have h0 : (⟨z, hz⟩ : Z.toSubmodule) = 0 := this
  have : z = 0 := congrArg Subtype.val h0
  simp [this]

end General

section Perm

variable {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] {G : Subgroup (Equiv.Perm ι)}

theorem permRep_apply (g : G) (v : ι → F) (j : ι) :
    permRep F G g v j = v ((g : Equiv.Perm ι).symm j) := rfl

theorem dotForm_comm (x y : ι → F) : dotForm x y = dotForm y x := by
  simp [dotForm, mul_comm]

theorem dotForm_invariant (g : G) (x y : ι → F) :
    dotForm (permRep F G g x) (permRep F G g y) = dotForm x y := by
  unfold dotForm
  simp only [permRep_apply]
  exact Equiv.sum_comp (g : Equiv.Perm ι).symm (fun j => x j * y j)

theorem dotForm_inv_left (g : G) (x y : ι → F) :
    dotForm (permRep F G g⁻¹ x) y = dotForm x (permRep F G g y) := by
  rw [← dotForm_invariant g (permRep F G g⁻¹ x) y, ← Module.End.mul_apply, ← map_mul]
  simp

/-- The dot product as a bilinear map. -/
def bil : (ι → F) →ₗ[F] (ι → F) →ₗ[F] F :=
  LinearMap.mk₂ F dotForm
    (by intros; simp [dotForm, add_mul, Finset.sum_add_distrib])
    (by intros; simp [dotForm, Finset.mul_sum, mul_assoc])
    (by intros; simp [dotForm, mul_add, Finset.sum_add_distrib])
    (by intros; simp [dotForm, Finset.mul_sum, mul_left_comm])

/-- `y ↦ ⟨·, y⟩|_X`. -/
def pairLin (X Y : Subrepresentation (permRep F G)) :
    Y.toSubmodule →ₗ[F] Module.Dual F X.toSubmodule :=
  (bil.domRestrict₁₂ X.toSubmodule Y.toSubmodule).flip

theorem pairLin_apply (X Y : Subrepresentation (permRep F G)) (y : Y.toSubmodule)
    (x : X.toSubmodule) : pairLin X Y y x = dotForm (x : ι → F) (y : ι → F) := rfl

noncomputable def pairMap (X Y : Subrepresentation (permRep F G)) :
    Representation.IntertwiningMap Y.toRepresentation X.toRepresentation.dual :=
  ⟨pairLin X Y, by
    intro g
    ext y x
    simp only [LinearMap.coe_comp, Function.comp_apply, pairLin_apply]
    have := dotForm_inv_left g (x : ι → F) (y : ι → F)
    simp only [Subrepresentation.toRepresentation, Representation.dual_apply,
      Module.Dual.transpose_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_comp,
      Function.comp_apply]
    exact this.symm⟩

theorem pairMap_injective (X Y : Subrepresentation (permRep F G))
    (hY : Y.toRepresentation.IsIrreducible) (x0 : ι → F) (hx0 : x0 ∈ X) (y0 : ι → F) (hy0 : y0 ∈ Y)
    (h : dotForm x0 y0 ≠ 0) : Function.Injective (pairMap X Y) := by
  have := hY
  rcases Representation.IsIrreducible.injective_or_eq_zero (pairMap X Y) with h1 | h1
  · exact h1
  · exfalso
    apply h
    have h2 : pairLin X Y ⟨y0, hy0⟩ ⟨x0, hx0⟩ = 0 := by
      have : pairMap X Y ⟨y0, hy0⟩ = 0 := by rw [h1]; rfl
      exact congrArg (fun f : Module.Dual F X.toSubmodule => f ⟨x0, hx0⟩) this
    exact h2

theorem core (X Y : Subrepresentation (permRep F G))
    (hX : X.toRepresentation.IsIrreducible) (hY : Y.toRepresentation.IsIrreducible)
    (x0 : ι → F) (hx0 : x0 ∈ X) (y0 : ι → F) (hy0 : y0 ∈ Y) (h : dotForm x0 y0 ≠ 0) :
    Nonempty (Y.toRepresentation.Equiv X.toRepresentation.dual) ∧
    Nonempty (X.toRepresentation.Equiv Y.toRepresentation.dual) := by
  have i1 := pairMap_injective X Y hY x0 hx0 y0 hy0 h
  have i2 := pairMap_injective Y X hX y0 hy0 x0 hx0 (by rwa [dotForm_comm])
  have e1 : Module.finrank F Y.toSubmodule ≤ Module.finrank F X.toSubmodule := by
    have := LinearMap.finrank_le_finrank_of_injective (f := (pairMap X Y).toLinearMap) i1
    rwa [Subspace.dual_finrank_eq] at this
  have e2 : Module.finrank F X.toSubmodule ≤ Module.finrank F Y.toSubmodule := by
    have := LinearMap.finrank_le_finrank_of_injective (f := (pairMap Y X).toLinearMap) i2
    rwa [Subspace.dual_finrank_eq] at this
  have hb1 : Function.Bijective (pairMap X Y) := by
    refine ⟨i1, ?_⟩
    have : Function.Surjective (pairMap X Y).toLinearMap := by
      rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
      · exact i1
      · rw [Subspace.dual_finrank_eq]; omega
    exact this
  have hb2 : Function.Bijective (pairMap Y X) := by
    refine ⟨i2, ?_⟩
    have : Function.Surjective (pairMap Y X).toLinearMap := by
      rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
      · exact i2
      · rw [Subspace.dual_finrank_eq]; omega
    exact this
  exact ⟨⟨(pairMap X Y).ofBijective hb1⟩, ⟨(pairMap Y X).ofBijective hb2⟩⟩

theorem decomp (hG : (Nat.card G : F) ≠ 0) (Q : (ι → F) → Prop) (h0 : Q 0)
    (hadd : ∀ a b, Q a → Q b → Q (a + b))
    (hZ : ∀ Z : Subrepresentation (permRep F G), Z.toRepresentation.IsIrreducible →
      ∀ z ∈ Z, Q z) (v : ι → F) : Q v := by
  haveI : NeZero (Nat.card G : F) := ⟨hG⟩
  haveI : Finite G := inferInstance
  have hss : IsSemisimpleModule (MonoidAlgebra F G) (permRep F G).asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).1 inferInstance
  have htop := IsSemisimpleModule.sSup_simples_eq_top (MonoidAlgebra F G) (permRep F G).asModule
  have hv : (permRep F G).asModuleEquiv.symm v ∈
      sSup { m : Submodule (MonoidAlgebra F G) (permRep F G).asModule | IsSimpleModule (MonoidAlgebra F G) m } := by
    rw [htop]; trivial
  rw [sSup_eq_iSup'] at hv
  refine Submodule.iSup_induction (motive := fun w => Q ((permRep F G).asModuleEquiv w))
    (fun N : {m : Submodule (MonoidAlgebra F G) (permRep F G).asModule //
      IsSimpleModule (MonoidAlgebra F G) m} => N.1) hv ?_ ?_ ?_
  · rintro ⟨N, hN⟩ w hw
    let Z : Subrepresentation (permRep F G) := Subrepresentation.ofSubmodule' N
    have hatom : IsAtom Z := by
      have h1 := (isSimpleModule_iff_isAtom.1 hN)
      exact (Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := permRep F G)).isAtom_iff Z |>.1 h1
    exact hZ Z (irred_of_atom Z hatom) _ hw
  · simpa using h0
  · intro a b ha hb
    simpa using hadd _ _ ha hb
  
theorem dotForm_zero_right (x : ι → F) : dotForm x 0 = 0 := by simp [dotForm]

theorem dotForm_add_right (x y z : ι → F) : dotForm x (y + z) = dotForm x y + dotForm x z := by
  simp [dotForm, mul_add, Finset.sum_add_distrib]

theorem dotForm_zero_left (x : ι → F) : dotForm 0 x = 0 := by simp [dotForm]

theorem dotForm_add_left (x y z : ι → F) : dotForm (x + y) z = dotForm x z + dotForm y z := by
  simp [dotForm, add_mul, Finset.sum_add_distrib]

theorem dotForm_single (x : ι → F) (j : ι) : dotForm x (Pi.single j 1) = x j := by
  simp [dotForm, Pi.single_apply]

theorem le_isotypic (W X : Subrepresentation (permRep F G))
    (e : Nonempty (X.toRepresentation.Equiv W.toRepresentation)) :
    X.toSubmodule ≤ isotypic W :=
  le_iSup₂ (f := fun (W' : Subrepresentation (permRep F G))
    (_ : Nonempty (W'.toRepresentation.Equiv W.toRepresentation)) => W'.toSubmodule) X e

theorem isotypic_induction (W : Subrepresentation (permRep F G)) (Q : (ι → F) → Prop)
    (h0 : Q 0) (hadd : ∀ a b, Q a → Q b → Q (a + b))
    (hX : ∀ X : Subrepresentation (permRep F G),
      Nonempty (X.toRepresentation.Equiv W.toRepresentation) → ∀ x ∈ X, Q x)
    (x : ι → F) (hx : x ∈ isotypic W) : Q x := by
  unfold isotypic at hx
  refine Submodule.iSup_induction (motive := Q) _ hx ?_ h0 hadd
  intro X y hy
  refine Submodule.iSup_induction (motive := Q) _ hy ?_ h0 hadd
  intro e z hz
  exact hX X e z hz

theorem pair_zero (W W' : Subrepresentation (permRep F G))
    (hW : W.toRepresentation.IsIrreducible) (hW' : W'.toRepresentation.IsIrreducible)
    (hne : IsEmpty (W'.toRepresentation.Equiv W.toRepresentation.dual)) :
    ∀ x ∈ isotypic W, ∀ y ∈ isotypic W', dotForm x y = 0 := by
  intro x hx y hy
  refine isotypic_induction W (fun x => ∀ y ∈ isotypic W', dotForm x y = 0)
    (fun y _ => dotForm_zero_left y) (fun a b ha hb y hy => by
      rw [dotForm_add_left, ha y hy, hb y hy, add_zero]) ?_ x hx y hy
  intro X ⟨φX⟩ x hxX y hy
  refine isotypic_induction W' (fun y => dotForm x y = 0) (dotForm_zero_right x)
    (fun a b ha hb => by rw [dotForm_add_right, ha, hb, add_zero]) ?_ y hy
  intro Y ⟨φY⟩ y hyY
  by_contra hne0
  have hXi := irred_of_equiv φX.symm hW
  have hYi := irred_of_equiv φY.symm hW'
  obtain ⟨⟨e⟩, -⟩ := core X Y hXi hYi x hxX y hyY hne0
  exact hne.false (φY.symm.trans (e.trans (dualEquiv φX.symm)))

theorem nondeg_left (hG : (Nat.card G : F) ≠ 0) (W W' : Subrepresentation (permRep F G))
    (hW : W.toRepresentation.IsIrreducible)
    (hφ : W'.toRepresentation.Equiv W.toRepresentation.dual) :
    ∀ x ∈ isotypic W, (∀ y ∈ isotypic W', dotForm x y = 0) → x = 0 := by
  intro x hx hxy
  have hall : ∀ v, dotForm x v = 0 := by
    refine decomp hG (fun v => dotForm x v = 0) (dotForm_zero_right x)
      (fun a b ha hb => by rw [dotForm_add_right, ha, hb, add_zero]) ?_
    intro Z hZ z hz
    by_cases hc : Nonempty (Z.toRepresentation.Equiv W.toRepresentation.dual)
    · obtain ⟨ψ⟩ := hc
      exact hxy z (le_isotypic W' Z ⟨ψ.trans hφ.symm⟩ hz)
    · rw [not_nonempty_iff] at hc
      exact pair_zero W Z hW hZ hc x hx z (le_isotypic Z Z ⟨Representation.Equiv.refl _⟩ hz)
  funext j
  have := hall (Pi.single j 1)
  rwa [dotForm_single] at this

theorem nondeg_right (hG : (Nat.card G : F) ≠ 0) (W W' : Subrepresentation (permRep F G))
    (hW : W.toRepresentation.IsIrreducible)
    (hφ : W'.toRepresentation.Equiv W.toRepresentation.dual) :
    ∀ y ∈ isotypic W', (∀ x ∈ isotypic W, dotForm x y = 0) → y = 0 := by
  intro y hy hxy
  have hW' := irred_of_equiv hφ.symm (dual_irred hW)
  have hall : ∀ v, dotForm v y = 0 := by
    refine decomp hG (fun v => dotForm v y = 0) (dotForm_zero_left y)
      (fun a b ha hb => by rw [dotForm_add_left, ha, hb, add_zero]) ?_
    intro Z hZ z hz
    by_cases hc : Nonempty (Z.toRepresentation.Equiv W.toRepresentation)
    · exact hxy z (le_isotypic W Z hc hz)
    · rw [not_nonempty_iff] at hc
      refine pair_zero Z W' hZ hW' ⟨fun ψ => hc.false ?_⟩ z
        (le_isotypic Z Z ⟨Representation.Equiv.refl _⟩ hz) y hy
      have χ := hφ.symm.trans ψ
      exact (doubleDual Z.toRepresentation).trans ((dualEquiv χ).trans
        (doubleDual W.toRepresentation).symm)
  funext j
  have := hall (Pi.single j 1)
  rw [dotForm_comm, dotForm_single] at this
  exact this

end Perm

end SymCircMM.Dev.Lem43

namespace SymCircMM

theorem chk_lemma_4_3_isotypic_pairing {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    (G : Subgroup (Equiv.Perm ι)) (hG : (Nat.card G : F) ≠ 0)
    (W W' : Subrepresentation (permRep F G)) (hW : W.toRepresentation.IsIrreducible)
    (hW' : W'.toRepresentation.IsIrreducible) :
    (IsEmpty (W'.toRepresentation.Equiv W.toRepresentation.dual) →
        ∀ x ∈ isotypic W, ∀ y ∈ isotypic W', dotForm x y = 0) ∧
    (Nonempty (W'.toRepresentation.Equiv W.toRepresentation.dual) →
        (∀ x ∈ isotypic W, (∀ y ∈ isotypic W', dotForm x y = 0) → x = 0) ∧
        (∀ y ∈ isotypic W', (∀ x ∈ isotypic W, dotForm x y = 0) → y = 0)) ∧
    (Nonempty (W'.toRepresentation.Equiv W.toRepresentation.dual) →
        ∀ u ∈ isotypic W, u ≠ 0 → ∃ w ∈ isotypic W', dotForm u w ≠ 0) := by
  refine ⟨fun h => Dev.Lem43.pair_zero W W' hW hW' h, ?_, ?_⟩
  · rintro ⟨φ⟩
    exact ⟨Dev.Lem43.nondeg_left hG W W' hW φ, Dev.Lem43.nondeg_right hG W W' hW φ⟩
  · rintro ⟨φ⟩ u hu hu0
    by_contra hcon
    push Not at hcon
    exact hu0 (Dev.Lem43.nondeg_left hG W W' hW φ u hu hcon)

end SymCircMM
end

theorem solution : type_of% @SymCircMM.chk_lemma_4_3_isotypic_pairing := @SymCircMM.chk_lemma_4_3_isotypic_pairing
