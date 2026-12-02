-- Prove2me | solution 1 for SymCircMM.corollary_4_10_abelian_transitive
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T01:34:07.907263+00:00
-- url     : https://prove2.me/submissions/c253cd4b-34d8-437e-9932-049332b0c318
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_4a.hex_55.Def_SymCircMM_Circuit_IsGSymmetric
import Definitions.hex_d6.hex_3d.Def_SymCircMM_permRep
import Theorems.hex_75.hex_fb.Thm_SymCircMM_corollary_4_9_multiplicity_free

section
set_option autoImplicit false

namespace SymCircMM.Dev.C410

open scoped MonoidAlgebra

/-- Key abstract lemma: in a cyclic semisimple module over a commutative ring, a linear map
out of an atom lands back in the atom. -/
theorem key {A P : Type*} [CommRing A] [AddCommGroup P] [Module A P] [IsSemisimpleModule A P]
    (u : P) (hu : ∀ x : P, ∃ c : A, x = c • u)
    (N : Submodule A P) (f : N →ₗ[A] P) (x : N) : f x ∈ N := by
  obtain ⟨C, hC⟩ := ComplementedLattice.exists_isCompl N
  have hu' : u ∈ N ⊔ C := by rw [hC.sup_eq_top]; trivial
  obtain ⟨n, hn, c', hc', hnc⟩ := Submodule.mem_sup.mp hu'
  obtain ⟨a, ha⟩ := hu n
  have hfix : ∀ y : P, y ∈ N → y = a • y := by
    intro y hy
    obtain ⟨cy, hcy⟩ := hu y
    have h1 : cy • c' ∈ N := by
      have : cy • c' = y - cy • n := by
        have : y = cy • n + cy • c' := by rw [hcy, ← smul_add, hnc]
        rw [this]; abel
      rw [this]
      exact N.sub_mem hy (N.smul_mem _ hn)
    have h2 : cy • c' ∈ C := C.smul_mem _ hc'
    have h3 : cy • c' = 0 := by
      have := hC.disjoint.le_bot ⟨h1, h2⟩
      simpa using this
    have h4 : y = cy • n := by
      rw [hcy, ← hnc, smul_add, h3, add_zero]
    calc y = cy • n := h4
      _ = a • y := by rw [ha, smul_smul, mul_comm, ← smul_smul, ← hcy]
  have hx := hfix (x : P) x.2
  have e1 : f x = a • f x := by
    conv_lhs => rw [show x = a • x from Subtype.ext hx]
    exact map_smul f a x
  obtain ⟨cy, hcy⟩ := hu (f x)
  have : f x = cy • n := by
    calc f x = a • f x := e1
      _ = a • cy • u := by rw [← hcy]
      _ = cy • n := by rw [ha, smul_smul, smul_smul, mul_comm]
  rw [this]
  exact N.smul_mem _ hn

theorem card_eq {ι : Type} [Fintype ι] [DecidableEq ι] (G : Subgroup (Equiv.Perm ι))
    (hab : ∀ a ∈ G, ∀ b ∈ G, a * b = b * a) (htr : ∀ i j : ι, ∃ g ∈ G, g i = j) (i0 : ι) :
    Nat.card G = Fintype.card ι := by
  rw [← Nat.card_eq_fintype_card]
  apply Nat.card_eq_of_bijective (fun g : G => (g : Equiv.Perm ι) i0)
  constructor
  · intro g h hgh
    apply Subtype.ext
    apply Equiv.ext
    intro j
    obtain ⟨k, hk, rfl⟩ := htr i0 j
    have hg := g.2
    have hh := h.2
    have e1 : (g : Equiv.Perm ι) (k i0) = k ((g : Equiv.Perm ι) i0) := by
      have := congrArg (fun p : Equiv.Perm ι => p i0) (hab _ hg _ hk)
      simpa using this
    have e2 : (h : Equiv.Perm ι) (k i0) = k ((h : Equiv.Perm ι) i0) := by
      have := congrArg (fun p : Equiv.Perm ι => p i0) (hab _ hh _ hk)
      simpa using this
    rw [e1, e2]
    exact congrArg k hgh
  · intro j
    obtain ⟨g, hg, hgj⟩ := htr i0 j
    exact ⟨⟨g, hg⟩, hgj⟩

theorem irreducible_of_atom {G V F : Type*} [Monoid G] [Field F] [AddCommGroup V] [Module F V]
    {ρ : Representation F G V} (W : Subrepresentation ρ) (h : IsAtom W) :
    W.toRepresentation.IsIrreducible := by
  have hW : W ≠ ⊥ := h.1
  refine { exists_pair_ne := ⟨⊥, ⊤, ?_⟩, eq_bot_or_eq_top := ?_ }
  · intro hbt
    apply hW
    apply Subrepresentation.ext
    show W.toSubmodule = ⊥
    rw [eq_bot_iff]
    intro v hv
    have : (⟨v, hv⟩ : W.toSubmodule) ∈ (⊤ : Subrepresentation W.toRepresentation).toSubmodule :=
      Submodule.mem_top
    rw [← hbt] at this
    have h0 : (⟨v, hv⟩ : W.toSubmodule) = 0 := this
    have := congrArg Subtype.val h0
    simpa using this
  · intro σ
    let up : Subrepresentation ρ :=
      ⟨σ.toSubmodule.map W.toSubmodule.subtype, by
        intro g v hv
        obtain ⟨w, hw, rfl⟩ := hv
        exact ⟨W.toRepresentation g w, σ.apply_mem_toSubmodule g hw, rfl⟩⟩
    have hle : up ≤ W := by
      intro v hv
      obtain ⟨w, _, rfl⟩ := hv
      exact w.2
    rcases h.le_iff.mp hle with h0 | h1
    · left
      apply Subrepresentation.ext
      show σ.toSubmodule = ⊥
      rw [eq_bot_iff]
      intro w hw
      have : (w : V) ∈ up.toSubmodule := ⟨w, hw, rfl⟩
      rw [h0] at this
      have h00 : (w : V) = 0 := this
      exact Subtype.ext h00
    · right
      apply Subrepresentation.ext
      show σ.toSubmodule = ⊤
      rw [eq_top_iff]
      intro w _
      have : (w : V) ∈ up.toSubmodule := by rw [h1]; exact w.2
      obtain ⟨y, hy, hyw⟩ := this
      have : y = w := Subtype.ext hyw
      rw [← this]; exact hy

section main
variable {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]

theorem exists_mf (G : Subgroup (Equiv.Perm ι))
    (hab : ∀ a ∈ G, ∀ b ∈ G, a * b = b * a) (htr : ∀ i j : ι, ∃ g ∈ G, g i = j)
    (hn : (Fintype.card ι : F) ≠ 0) :
    (Nat.card G : F) ≠ 0 ∧
    ∃ (r : ℕ) (W : Fin r → Subrepresentation (permRep F G)),
      (∀ s, (W s).toRepresentation.IsIrreducible) ∧
      (∀ s t, s ≠ t → IsEmpty ((W s).toRepresentation.Equiv (W t).toRepresentation)) ∧
      iSupIndep (fun s => (W s).toSubmodule) ∧ (⨆ s, (W s).toSubmodule) = ⊤ := by
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    apply hn
    simp
  obtain ⟨i0⟩ := hne
  have hcard := card_eq G hab htr i0
  have hG : (Nat.card G : F) ≠ 0 := by rw [hcard]; exact hn
  refine ⟨hG, ?_⟩
  have : NeZero (Nat.card G : F) := ⟨hG⟩
  let _ : CommGroup G :=
    { (inferInstance : Group G) with mul_comm := fun a b => Subtype.ext (hab _ a.2 _ b.2) }
  let ρ := permRep F G
  have : IsSemisimpleModule F[G] ρ.asModule := inferInstance
  let u : ρ.asModule := ρ.asModuleEquiv.symm (Pi.single i0 1)
  have hbasis : ∀ j : ι, (ρ.asModuleEquiv.symm (Pi.single j (1:F)) : ρ.asModule) ∈
      Submodule.span F[G] {u} := by
    intro j
    obtain ⟨g, hg, rfl⟩ := htr i0 j
    refine Submodule.mem_span_singleton.mpr ⟨MonoidAlgebra.single ⟨g, hg⟩ 1, ?_⟩
    rw [Representation.single_smul]
    simp only [u, LinearEquiv.apply_symm_apply, one_smul]
    apply ρ.asModuleEquiv.injective
    simp only [LinearEquiv.apply_symm_apply]
    ext k
    show (Pi.single i0 (1:F) : ι → F) ((g : Equiv.Perm ι).symm k) = (Pi.single (g i0) 1 : ι → F) k
    simp [Pi.single_apply, Equiv.symm_apply_eq]
  have hu : ∀ x : ρ.asModule, ∃ c : F[G], x = c • u := by
    intro x
    have hx : x ∈ Submodule.span F[G] {u} := by
      have : x = ∑ j, (ρ.asModuleEquiv x j) • ρ.asModuleEquiv.symm (Pi.single j (1:F)) := by
        apply ρ.asModuleEquiv.injective
        simp only [map_sum, map_smul, LinearEquiv.apply_symm_apply]
        funext k
        simp [Finset.sum_apply, Pi.single_apply]
      rw [this]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_of_tower_mem _ _ (hbasis j)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
    exact ⟨c, hc.symm⟩
  have : IsNoetherian F[G] ρ.asModule := isNoetherian_of_tower F inferInstance
  obtain ⟨S, hSi, hSt, hSs⟩ := IsSemisimpleModule.exists_sSupIndep_sSup_simples_eq_top F[G] ρ.asModule
  have hfin : S.Finite := WellFoundedGT.finite_of_sSupIndep hSi
  have : Finite S := hfin.to_subtype
  let e : S ≃ Fin (Nat.card S) := Finite.equivFin S
  let N : Fin (Nat.card S) → Submodule F[G] ρ.asModule := fun k => ((e.symm k : S) : Submodule F[G] ρ.asModule)
  have hNind : iSupIndep N := ((sSupIndep_iff S).mp hSi).comp e.symm.injective
  have hNsup : (⨆ k, N k) = ⊤ := by
    calc (⨆ k, N k) = ⨆ s : S, (s : Submodule F[G] ρ.asModule) :=
          e.symm.iSup_comp (g := fun s : S => (s : Submodule F[G] ρ.asModule))
      _ = sSup S := (sSup_eq_iSup' S).symm
      _ = ⊤ := hSt
  have hNatom : ∀ k, IsAtom (N k) := fun k =>
    isSimpleModule_iff_isAtom.mp (hSs _ (e.symm k).2)
  let W : Fin (Nat.card S) → Subrepresentation ρ := fun k => Subrepresentation.ofSubmodule' (N k)
  have hWatom : ∀ k, IsAtom (W k) := fun k =>
    (OrderIso.isAtom_iff (Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)).symm _).mpr (hNatom k)
  refine ⟨Nat.card S, W, fun k => irreducible_of_atom _ (hWatom k), ?_, ?_, ?_⟩
  · intro s t hst
    refine ⟨fun E => ?_⟩
    let toFun : N s → ρ.asModule := fun x =>
      (E.toLinearEquiv ⟨x.1, x.2⟩).1
    have hadd : ∀ x y, toFun (x + y) = toFun x + toFun y := by
      intro x y
      have : (⟨(x + y).1, (x + y).2⟩ : (W s).toSubmodule) = ⟨x.1, x.2⟩ + ⟨y.1, y.2⟩ := rfl
      show (E.toLinearEquiv ⟨(x + y).1, (x + y).2⟩).1 = _
      rw [this, map_add]
      rfl
    have hsingle : ∀ (g : G) (c : F) (x : N s),
        toFun (MonoidAlgebra.single g c • x) = MonoidAlgebra.single g c • toFun x := by
      intro g c x
      have h1 : (⟨(MonoidAlgebra.single g c • x : N s).1, (MonoidAlgebra.single g c • x : N s).2⟩ :
          (W s).toSubmodule) = c • (W s).toRepresentation g ⟨x.1, x.2⟩ := by
        apply Subtype.ext
        simp [Subrepresentation.toRepresentation]
        rfl
      show (E.toLinearEquiv ⟨(MonoidAlgebra.single g c • x : N s).1,
        (MonoidAlgebra.single g c • x : N s).2⟩).1 = _
      rw [h1, map_smul]
      have h2 : E.toLinearEquiv (((W s).toRepresentation g) ⟨x.1, x.2⟩) =
          (W t).toRepresentation g (E.toLinearEquiv ⟨x.1, x.2⟩) :=
        LinearMap.congr_fun (E.toIntertwiningMap.isIntertwining' g) ⟨x.1, x.2⟩
      rw [h2]
      exact (Representation.single_smul (ρ := ρ) c g (toFun x)).symm
    have hzero : toFun 0 = 0 := by
      have := hadd 0 0
      simpa using this
    have hsm : ∀ (a : F[G]) (x : N s), toFun (a • x) = a • toFun x := by
      intro a
      induction a using MonoidAlgebra.induction_linear with
      | zero => intro x; simp only [zero_smul, hzero]
      | add a b ha hb => intro x; rw [add_smul, hadd, ha, hb, add_smul]
      | single g c => exact hsingle g c
    let f : N s →ₗ[F[G]] ρ.asModule := ⟨⟨toFun, hadd⟩, hsm⟩
    have hmem : N t ≤ N s := by
      intro y hy
      let y' := E.toLinearEquiv.symm ⟨y, hy⟩
      have : f ⟨y'.1, y'.2⟩ = y := by
        have h3 : f ⟨y'.1, y'.2⟩ = (E.toLinearEquiv y').1 := rfl
        have h4 : E.toLinearEquiv y' = ⟨y, hy⟩ := E.toLinearEquiv.apply_symm_apply _
        rw [h3, h4]
      rw [← this]
      exact key u hu (N s) f _
    rcases (hNatom s).le_iff.mp hmem with h0 | h0
    · exact (hNatom t).1 h0
    · exact hst (hNind.injective (fun k => (hNatom k).1) h0).symm
  · have hint : DirectSum.IsInternal N :=
      (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top N).2 ⟨hNind, hNsup⟩
    have hint' : DirectSum.IsInternal (fun k => (W k).toSubmodule) := hint
    exact ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1 hint').1
  · have hint : DirectSum.IsInternal N :=
      (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top N).2 ⟨hNind, hNsup⟩
    have hint' : DirectSum.IsInternal (fun k => (W k).toSubmodule) := hint
    exact ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1 hint').2

end main

end SymCircMM.Dev.C410

namespace SymCircMM

theorem chk_corollary_4_10_abelian_transitive {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    (G : Subgroup (Equiv.Perm ι)) (hab : ∀ a ∈ G, ∀ b ∈ G, a * b = b * a)
    (htr : ∀ i j : ι, ∃ g ∈ G, g i = j) (hn : (Fintype.card ι : F) ≠ 0) :
    (∀ {γ : Type} [Fintype γ] (C : Circuit F (MMVar ι) γ), C.IsGSymmetric G → C.ComputesMM →
        Fintype.card ι ^ 3 ≤ 2 * C.size) ∧
    (∃ (γ : Type) (_ : Fintype γ) (C : Circuit F (MMVar ι) γ) (out : ι × ι → γ),
        C.IsGSymmetricStrict G out ∧ C.ComputesMMAt out ∧ C.size ≤ 3 * Fintype.card ι ^ 3) := by
  obtain ⟨hG, hmf⟩ := Dev.C410.exists_mf (F := F) G hab htr hn
  exact corollary_4_9_multiplicity_free G hG hmf

end SymCircMM
end

theorem solution : type_of% @SymCircMM.chk_corollary_4_10_abelian_transitive := @SymCircMM.chk_corollary_4_10_abelian_transitive
