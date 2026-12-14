-- Prove2me | solution 1 for AsymSpecConn.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T11:34:55.841228+00:00
-- url     : https://prove2.me/submissions/fd3fb281-613f-4943-b315-1a2804b7c2b3

import Mathlib
import Definitions.hex_84.hex_ee.Def_AsymSpecConn_permRep

set_option autoImplicit false

open scoped TensorProduct

open AsymSpecConn

namespace P2M_448b1b70

open Module PiTensorProduct

/-- the commutant of the permutation action -/
noncomputable def commutant (V : Type*) [AddCommGroup V] [Module ℂ V] (n : ℕ) :
    Submodule ℂ (Module.End ℂ (⨂[ℂ] _ : Fin n, V)) where
  carrier := {T | ∀ σ : Equiv.Perm (Fin n), T ∘ₗ permRep ℂ V n σ = permRep ℂ V n σ ∘ₗ T}
  add_mem' := by
    intro a b ha hb σ
    rw [LinearMap.add_comp, LinearMap.comp_add, ha σ, hb σ]
  zero_mem' := by
    intro σ
    rw [LinearMap.zero_comp, LinearMap.comp_zero]
  smul_mem' := by
    intro c a ha σ
    rw [LinearMap.smul_comp, LinearMap.comp_smul, ha σ]

lemma card_le {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {n : ℕ}
    [Module.Finite ℂ (commutant V n)]
    (ι : Type*) [Fintype ι] [DecidableEq ι]
    (U : ι → Subrepresentation (permRep ℂ V n))
    (hU : DirectSum.IsInternal (fun j => (U j).toSubmodule))
    (hne : ∀ j, (U j).toSubmodule ≠ ⊥) :
    Fintype.card ι ≤ finrank ℂ (commutant V n) := by
  let P : ι → Module.End ℂ (⨂[ℂ] _ : Fin n, V) := fun j =>
    (U j).toSubmodule.subtype ∘ₗ
      (DirectSum.component ℂ ι (fun j => (U j).toSubmodule) j) ∘ₗ
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap (fun j => (U j).toSubmodule)) hU).symm.toLinearMap
  have hP_apply : ∀ j x, P j x =
      (((LinearEquiv.ofBijective (DirectSum.coeLinearMap (fun j => (U j).toSubmodule)) hU).symm x) j :
        (⨂[ℂ] _ : Fin n, V)) := fun j x => rfl
  have hP_same : ∀ j x, x ∈ (U j).toSubmodule → P j x = x := by
    intro j x hx
    rw [hP_apply, hU.ofBijective_coeLinearMap_of_mem hx]
  have hP_ne : ∀ i j, i ≠ j → ∀ x, x ∈ (U i).toSubmodule → P j x = 0 := by
    intro i j hij x hx
    rw [hP_apply, hU.ofBijective_coeLinearMap_of_mem_ne hij hx]
    rfl
  have hspan : Submodule.span ℂ (⋃ i, ((U i).toSubmodule : Set (⨂[ℂ] _ : Fin n, V))) = ⊤ := by
    rw [← Submodule.iSup_eq_span]; exact hU.submodule_iSup_eq_top
  have hPmem : ∀ j, P j ∈ commutant V n := by
    intro j σ
    apply LinearMap.ext_on hspan
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    have hσx : permRep ℂ V n σ x ∈ (U i).toSubmodule := (U i).apply_mem_toSubmodule σ hi
    simp only [LinearMap.comp_apply]
    by_cases hij : i = j
    · subst hij; rw [hP_same _ _ hσx, hP_same _ _ hi]
    · rw [hP_ne i j hij _ hσx, hP_ne i j hij _ hi, map_zero]
  have hli : LinearIndependent ℂ (fun j => (⟨P j, hPmem j⟩ : commutant V n)) := by
    apply LinearIndependent.of_comp (commutant V n).subtype
    rw [linearIndependent_iff']
    intro s g hg i hi
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hne i)
    have hgx := LinearMap.congr_fun hg x
    simp only [Function.comp_apply, Submodule.subtype_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.zero_apply] at hgx
    rw [Finset.sum_eq_single i] at hgx
    · rw [hP_same i x hx] at hgx
      exact (smul_eq_zero.mp hgx).resolve_right hx0
    · intro b _ hbi
      rw [hP_ne i b (Ne.symm hbi) x hx, smul_zero]
    · intro h; exact absurd hi h
  exact hli.fintype_card_le_finrank

lemma exists_perm_of_card_fiber {α : Type*} [DecidableEq α] {n : ℕ} (f g : Fin n → α)
    (h : ∀ a, (Finset.univ.filter (fun m => f m = a)).card =
      (Finset.univ.filter (fun m => g m = a)).card) :
    ∃ τ : Equiv.Perm (Fin n), ∀ m, g (τ m) = f m := by
  have e : ∀ a, {m // f m = a} ≃ {m // g m = a} := fun a =>
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype]; exact h a)
  exact ⟨Equiv.ofFiberEquiv e, fun m => Equiv.ofFiberEquiv_map e m⟩

section basis

variable (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (n : ℕ)

/-- the tensor basis -/
noncomputable def B : Basis (Fin n → Fin (finrank ℂ V)) ℂ (⨂[ℂ] _ : Fin n, V) :=
  Basis.piTensorProduct (fun _ : Fin n => Module.finBasis ℂ V)

variable {V n}

lemma B_apply (p : Fin n → Fin (finrank ℂ V)) :
    B V n p = tprod ℂ (fun m => Module.finBasis ℂ V (p m)) :=
  Basis.piTensorProduct_apply _ _

lemma permRep_B (σ : Equiv.Perm (Fin n)) (p : Fin n → Fin (finrank ℂ V)) :
    permRep ℂ V n σ (B V n p) = B V n (p ∘ σ.symm) := by
  rw [B_apply, B_apply]
  show PiTensorProduct.reindex ℂ (fun _ : Fin n => V) σ (tprod ℂ _) = _
  rw [PiTensorProduct.reindex_tprod]
  rfl

lemma B_repr_permRep (σ : Equiv.Perm (Fin n)) (y : ⨂[ℂ] _ : Fin n, V)
    (q : Fin n → Fin (finrank ℂ V)) :
    (B V n).repr (permRep ℂ V n σ y) q = (B V n).repr y (q ∘ σ) := by
  have h : ((B V n).coord q) ∘ₗ (permRep ℂ V n σ) = (B V n).coord (q ∘ σ) := by
    apply (B V n).ext
    intro p
    simp only [LinearMap.comp_apply, Basis.coord_apply, permRep_B, Basis.repr_self,
      Finsupp.single_apply]
    have hiff : (p ∘ σ.symm = q) ↔ (p = q ∘ σ) := by
      constructor
      · rintro rfl; funext m; simp
      · rintro rfl; funext m; simp
    simp only [hiff]
  have := LinearMap.congr_fun h y
  simpa using this

/-- matrix entries in the tensor basis -/
noncomputable def entry (T : Module.End ℂ (⨂[ℂ] _ : Fin n, V)) (q p : Fin n → Fin (finrank ℂ V)) :
    ℂ := (B V n).repr (T (B V n p)) q

lemma entry_inv {T : Module.End ℂ (⨂[ℂ] _ : Fin n, V)} (hT : T ∈ commutant V n)
    (τ : Equiv.Perm (Fin n)) (q p : Fin n → Fin (finrank ℂ V)) :
    entry T (q ∘ τ) (p ∘ τ) = entry T q p := by
  have h1 := LinearMap.congr_fun (hT τ) (B V n (p ∘ τ))
  simp only [LinearMap.comp_apply] at h1
  rw [permRep_B] at h1
  have h2 : (p ∘ τ) ∘ τ.symm = p := by funext m; simp
  rw [h2] at h1
  unfold entry
  rw [h1, B_repr_permRep]

variable (V n) in
/-- the type of a pair of index functions -/
noncomputable def typ (qp : (Fin n → Fin (finrank ℂ V)) × (Fin n → Fin (finrank ℂ V))) :
    Fin (finrank ℂ V) × Fin (finrank ℂ V) → Fin (n + 1) :=
  fun ab => ⟨(Finset.univ.filter (fun m => (qp.1 m, qp.2 m) = ab)).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩

lemma entry_eq_of_typ {T : Module.End ℂ (⨂[ℂ] _ : Fin n, V)} (hT : T ∈ commutant V n)
    (qp qp' : (Fin n → Fin (finrank ℂ V)) × (Fin n → Fin (finrank ℂ V)))
    (h : typ V n qp = typ V n qp') : entry T qp'.1 qp'.2 = entry T qp.1 qp.2 := by
  obtain ⟨τ, hτ⟩ := exists_perm_of_card_fiber (fun m => (qp'.1 m, qp'.2 m))
    (fun m => (qp.1 m, qp.2 m)) (fun a => (congrArg Fin.val (congrFun h a)).symm)
  have h1 : qp'.1 = qp.1 ∘ τ := by
    funext m; exact (congrArg Prod.fst (hτ m)).symm
  have h2 : qp'.2 = qp.2 ∘ τ := by
    funext m; exact (congrArg Prod.snd (hτ m)).symm
  rw [h1, h2, entry_inv hT]

variable (V n) in
/-- the injective linear map recording one entry per type -/
noncomputable def Φ : (commutant V n) →ₗ[ℂ]
    ((Fin (finrank ℂ V) × Fin (finrank ℂ V) → Fin (n + 1)) → ℂ) :=
  LinearMap.pi (fun c => by
    classical
    exact if h : ∃ qp, typ V n qp = c then
      ((B V n).coord h.choose.1 ∘ₗ LinearMap.applyₗ (B V n h.choose.2)) ∘ₗ
        (commutant V n).subtype
    else 0)

lemma Φ_injective : Function.Injective (Φ V n) := by
  intro T1 T2 hT
  apply Subtype.ext
  apply (B V n).ext
  intro p
  apply (B V n).ext_elem
  intro q
  have h : ∃ qp, typ V n qp = typ V n (q, p) := ⟨(q, p), rfl⟩
  have hc := congrFun hT (typ V n (q, p))
  simp only [Φ, LinearMap.pi_apply, dif_pos h, LinearMap.comp_apply, Submodule.subtype_apply,
    LinearMap.applyₗ_apply_apply, Basis.coord_apply] at hc
  have e1 := entry_eq_of_typ T1.2 h.choose (q, p) h.choose_spec
  have e2 := entry_eq_of_typ T2.2 h.choose (q, p) h.choose_spec
  exact e1.trans (hc.trans e2.symm)

lemma finrank_commutant_le [Module.Finite ℂ (commutant V n)] :
    finrank ℂ (commutant V n) ≤ (n + 1) ^ (finrank ℂ V ^ 2) := by
  have := LinearMap.finrank_le_finrank_of_injective (Φ_injective (V := V) (n := n))
  rw [Module.finrank_fintype_fun_eq_card] at this
  simpa [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, sq] using this

end basis

end P2M_448b1b70

open P2M_448b1b70 in
theorem solution (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (hd : 1 ≤ Module.finrank ℂ V) (n : ℕ) (hn : 1 ≤ n) (ι : Type*) [Fintype ι] [DecidableEq ι]
    (U : ι → Subrepresentation (permRep ℂ V n))
    (hU : DirectSum.IsInternal (fun j => (U j).toSubmodule))
    (hirr : ∀ j, (U j).toRepresentation.IsIrreducible) :
    Fintype.card ι ≤ (n + 1) ^ (Module.finrank ℂ V ^ 2) := by
  have hne : ∀ j, (U j).toSubmodule ≠ ⊥ := by
    intro j h
    haveI := hirr j
    apply (bot_ne_top : (⊥ : Subrepresentation (U j).toRepresentation) ≠ ⊤)
    apply Subrepresentation.ext
    haveI : Subsingleton (U j).toSubmodule := Submodule.subsingleton_iff_eq_bot.mpr h
    haveI : Subsingleton (Submodule ℂ (U j).toSubmodule) := (Submodule.subsingleton_iff ℂ).mpr ‹_›
    exact Subsingleton.elim _ _
  haveI : Module.Finite ℂ (⨂[ℂ] _ : Fin n, V) := Module.Finite.of_basis (B V n)
  haveI : Module.Finite ℂ (commutant V n) := inferInstance
  exact (card_le ι U hU hne).trans finrank_commutant_le
