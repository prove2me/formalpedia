-- Prove2me | solution 1 for DaviesMFHeis.corollary_A_3
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T01:03:57.573025+00:00
-- url     : https://prove2.me/submissions/2ae6ea4e-bfed-44b8-91b3-2127ce5f2498

import Mathlib
import Definitions.hex_3d.hex_3f.Def_RepGQML_IsUnitaryRep
import Definitions.hex_29.hex_04.Def_DaviesMFHeis_Rep
/- Adapted from the Tau Ceti contributors' orthogonal decomposition,
   published under Apache 2.0, for the mission's algebraic representation. -/
open RepGQML
open scoped InnerProductSpace
namespace AppendixSplitting
variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  {π : Representation 𝕜 G V} [FiniteDimensional 𝕜 V]
private theorem exists_atom {σ : Subrepresentation π} (hσ : σ ≠ ⊥) :
    ∃ τ : Subrepresentation π, τ ≤ σ ∧ IsAtom τ := by
  obtain ⟨τ,hmin⟩ := exists_minimalFor_of_wellFoundedLT
    (fun τ : Subrepresentation π => τ ≠ ⊥ ∧ τ ≤ σ) (fun τ => Module.finrank 𝕜 τ.toSubmodule)
    ⟨σ,hσ,le_rfl⟩
  obtain ⟨hτ,hτσ⟩ := hmin.1
  refine ⟨τ,hτσ,hτ,fun υ hυ => ?_⟩
  by_contra hn
  exact hmin.not_prop_of_lt (Submodule.finrank_lt_finrank_of_lt
    (show υ.toSubmodule < τ.toSubmodule from hυ)) ⟨hn,hυ.le.trans hτσ⟩
private def orth (hπ : IsUnitaryRep π) (τ : Subrepresentation π) : Subrepresentation π where
  toSubmodule := τ.toSubmoduleᗮ
  apply_mem_toSubmodule g x hx := by
    intro y hy
    have h := hπ g (π g⁻¹ y) x
    rw [show π g (π g⁻¹ y) = y by
      change (π g * π g⁻¹) y = y
      rw [← map_mul, mul_inv_cancel, map_one]; rfl] at h
    exact h.trans (hx _ (τ.apply_mem_toSubmodule g⁻¹ hy))
private theorem split (hπ : IsUnitaryRep π) {σ : Subrepresentation π} (hn : σ ≠ ⊥) :
    ∃ τ ω : Subrepresentation π, IsAtom τ ∧ τ ⊔ ω = σ ∧
      ω.toSubmodule = τ.toSubmoduleᗮ ⊓ σ.toSubmodule ∧ ω.toSubmodule < σ.toSubmodule := by
  obtain ⟨τ,ht,hτ⟩ := exists_atom hn
  have hτbot : τ.toSubmodule ≠ ⊥ := fun h => hτ.1 (Subrepresentation.toSubmodule_injective (show τ.toSubmodule = (⊥ : Subrepresentation π).toSubmodule from h))
  refine ⟨τ,orth hπ τ ⊓ σ,hτ,Subrepresentation.toSubmodule_injective
    (Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection (show τ.toSubmodule ≤ σ.toSubmodule from ht)),rfl,?_⟩
  refine lt_of_le_of_ne inf_le_right fun heq => hτbot (le_bot_iff.mp ?_)
  exact Submodule.orthogonal_disjoint τ.toSubmodule le_rfl
    ((show τ.toSubmodule ≤ σ.toSubmodule from ht).trans (heq ▸ inf_le_left))
private theorem atom_irred {σ : Subrepresentation π} (hσ : IsAtom σ) :
    σ.toRepresentation.IsIrreducible := by
  have hn : σ.toSubmodule ≠ ⊥ := fun h => hσ.1 (Subrepresentation.toSubmodule_injective (show σ.toSubmodule = (⊥ : Subrepresentation π).toSubmodule from h))
  letI : Nontrivial σ.toSubmodule := Submodule.nontrivial_iff_ne_bot.mpr hn
  letI : Nontrivial (Subrepresentation σ.toRepresentation) :=
    ⟨⟨⊥, ⊤, fun h => (_root_.bot_ne_top (α := Submodule 𝕜 σ.toSubmodule))
      (congrArg Subrepresentation.toSubmodule h)⟩⟩
  refine ⟨fun T => ?_⟩
  let S : Subrepresentation π := ⟨T.toSubmodule.map σ.toSubmodule.subtype, by
    rintro g _ ⟨x,hx,rfl⟩
    exact ⟨σ.toRepresentation g x,T.apply_mem_toSubmodule g hx,rfl⟩⟩
  have hs : S ≤ σ := by rintro _ ⟨x,_,rfl⟩; exact x.2
  rcases eq_or_lt_of_le hs with he|hl
  · right
    apply Subrepresentation.toSubmodule_injective
    apply top_unique
    intro x _
    obtain ⟨z,hz,hzx⟩ := show (x : V) ∈ S.toSubmodule from (congrArg (fun Q : Subrepresentation π => (x : V) ∈ Q.toSubmodule) he).mpr x.2
    exact (Subtype.ext hzx : z = x) ▸ hz
  · left
    apply Subrepresentation.toSubmodule_injective
    apply le_bot_iff.mp
    intro x hx
    have h : (x : V) ∈ S.toSubmodule := ⟨x,hx,rfl⟩
    rw [hσ.2 _ hl] at h
    exact Subtype.ext (show (x : V) = 0 from h)
private theorem exists_atom_family_of_sup_eq {τ : Subrepresentation π}
    (hτ : IsAtom τ) {n : ℕ} {U : Fin n → Subrepresentation π}
    (hatom : ∀ i, IsAtom (U i)) {σ ω : Subrepresentation π}
    (hiSup : ⨆ i, (U i).toSubmodule = ω.toSubmodule)
    (horth : Pairwise fun i j ↦
      ∀ v ∈ (U i).toSubmodule, ∀ w ∈ (U j).toSubmodule, ⟪v, w⟫_𝕜 = 0)
    (hmix : ∀ j : Fin n, ∀ v ∈ τ.toSubmodule, ∀ w ∈ (U j).toSubmodule, ⟪v, w⟫_𝕜 = 0)
    (hsup : τ ⊔ ω = σ) :
    ∃ (n : ℕ) (U : Fin n → Subrepresentation π),
      (∀ i, IsAtom (U i)) ∧ ⨆ i, (U i).toSubmodule = σ.toSubmodule ∧
        Pairwise fun i j ↦
          ∀ v ∈ (U i).toSubmodule, ∀ w ∈ (U j).toSubmodule, ⟪v, w⟫_𝕜 = 0 := by
  refine ⟨n + 1, Fin.cons τ U, ?_, ?_, ?_⟩
  · intro i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · simpa using hτ
    · simpa using hatom j
  · have splitSup (F : Fin (n+1) → Submodule 𝕜 V) :
        (⨆ i, F i) = F 0 ⊔ ⨆ j : Fin n, F j.succ := by
      apply le_antisymm
      · apply iSup_le
        intro i
        rcases Fin.eq_zero_or_eq_succ i with rfl|⟨j,rfl⟩
        · exact le_sup_left
        · exact (le_iSup (fun k : Fin n => F k.succ) j).trans le_sup_right
      · exact sup_le (le_iSup F 0) (iSup_le fun j => le_iSup F j.succ)
    refine (splitSup (fun i => (Fin.cons (α := fun _ : Fin (n+1) => Subrepresentation π) τ U i).toSubmodule)).trans ?_
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [hiSup, ← Subrepresentation.toSubmodule_sup, hsup]
  · rw [pairwise_fin_succ_iff]
    refine ⟨fun i v hv w hw ↦ ?_, fun j ↦ ?_, ?_⟩
    · simp only [Fin.cons_succ, Fin.cons_zero] at hv hw
      exact inner_eq_zero_symm.mp (hmix i w hw v hv)
    · simpa using hmix j
    · simpa using horth

/-- The descent behind `exists_orthogonal_irreducible_decomposition`: every subrepresentation of a
finite-dimensional unitary representation is the supremum of a finite, pairwise orthogonal family
of atoms. The extra numeral `m` is a bound on the dimension, giving the induction something to
decrease. -/
private theorem exists_atom_family_aux (hπ : IsUnitaryRep π) :
    ∀ (m : ℕ) (σ : Subrepresentation π),
      Module.finrank 𝕜 σ.toSubmodule ≤ m →
      ∃ (n : ℕ) (U : Fin n → Subrepresentation π),
        (∀ i, IsAtom (U i)) ∧ ⨆ i, (U i).toSubmodule = σ.toSubmodule ∧
          Pairwise fun i j ↦
            ∀ v ∈ (U i).toSubmodule, ∀ w ∈ (U j).toSubmodule, ⟪v, w⟫_𝕜 = 0 := by
  intro m
  induction m with
  | zero =>
    intro σ hle
    refine ⟨0, Fin.elim0, fun i ↦ i.elim0, ?_, fun i ↦ i.elim0⟩
    rw [iSup_of_empty, Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hle)]
  | succ m ih =>
    intro σ hle
    rcases eq_or_ne σ ⊥ with rfl | hσ
    · exact ⟨0, Fin.elim0, fun i ↦ i.elim0, by rw [iSup_of_empty,
        show (⊥ : Subrepresentation π).toSubmodule = ⊥ from rfl], fun i ↦ i.elim0⟩
    obtain ⟨τ, ω, hτ, hsup, hωsub, hωlt⟩ := split hπ hσ
    have hωle : Module.finrank 𝕜 ω.toSubmodule ≤ m := by
      have := Submodule.finrank_lt_finrank_of_lt hωlt
      omega
    obtain ⟨n, U, hatom, hiSup, horth⟩ := ih ω hωle
    -- every block of the recursive decomposition lands in the orthogonal complement of the atom
    have hUorth : ∀ j : Fin n, (U j).toSubmodule ≤ τ.toSubmoduleᗮ := fun j ↦
      le_trans (hiSup ▸ le_iSup (fun i ↦ (U i).toSubmodule) j) (hωsub ▸ inf_le_left)
    exact exists_atom_family_of_sup_eq hτ hatom hiSup horth
      (fun j v hv w hw ↦ (Submodule.mem_orthogonal _ w).mp (hUorth j hw) v hv) hsup


end AppendixSplitting
open AppendixSplitting


open DaviesMFHeis
namespace AppendixA3
variable {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
private theorem irred_sub {R : Representation ℂ G V} {P : Subrepresentation R} (hp : IsAtom P) :
    IsIrreducibleSub R P.toSubmodule := by
  refine ⟨fun g _ hx => P.apply_mem_toSubmodule g hx,fun h => hp.1 (Subrepresentation.toSubmodule_injective (show P.toSubmodule = (⊥ : Subrepresentation R).toSubmodule from h)),?_⟩
  intro X hle hX
  let Q : Subrepresentation R := ⟨X,fun g _ hx => hX g _ hx⟩
  rcases eq_or_lt_of_le (show Q ≤ P from hle) with e|lt
  · exact Or.inr (congrArg Subrepresentation.toSubmodule e)
  · exact Or.inl (congrArg Subrepresentation.toSubmodule (hp.2 _ lt))

private theorem proj_comm {R : Representation ℂ G V} (hr : IsUnitaryRep R)
    (P : Subrepresentation R) (g : G) (v : V) :
    P.toSubmodule.starProjection (R g v) = R g (P.toSubmodule.starProjection v) := by
  refine Submodule.eq_starProjection_of_mem_orthogonal' (z := R g (v - P.toSubmodule.starProjection v))
    (P.apply_mem_toSubmodule g (P.toSubmodule.starProjection_apply_mem v))
    ((AppendixSplitting.orth hr P).apply_mem_toSubmodule g (P.toSubmodule.sub_starProjection_mem_orthogonal v)) ?_
  rw [← map_add, add_sub_cancel]

private theorem atom_orth {R : Representation ℂ G V} (hr : IsUnitaryRep R)
    (P Q : Subrepresentation R) (hp : IsAtom P) (hq : IsAtom Q)
    (hne : ¬ SubEquivalent R P.toSubmodule Q.toSubmodule) : P.toSubmodule ⟂ Q.toSubmodule := by
  let f := Q.toSubmodule.orthogonalProjectionOnto.toLinearMap.comp P.toSubmodule.subtype
  let T : Representation.IntertwiningMap P.toRepresentation Q.toRepresentation :=
    f.intertwiningMap_of_isIntertwiningMap _ _ (fun g x => Subtype.ext (proj_comm hr Q g x.val))
  letI := AppendixSplitting.atom_irred hp
  letI := AppendixSplitting.atom_irred hq
  rcases Representation.IsIrreducible.bijective_or_eq_zero T with hb|hz
  · exfalso
    apply hne
    refine ⟨Q.toSubmodule.starProjection.toLinearMap,⟨fun x _ => Q.toSubmodule.starProjection_apply_mem x,?_,?_⟩,
      fun g x _ => proj_comm hr Q g x⟩
    · intro x hx y hy he
      exact congrArg Subtype.val (hb.1 (show T ⟨x,hx⟩ = T ⟨y,hy⟩ from Subtype.ext he))
    · intro x hx
      obtain ⟨y,hy⟩ := hb.2 ⟨x,hx⟩
      exact ⟨y.val,y.2, congrArg Subtype.val hy⟩
  · intro x hx
    apply Submodule.orthogonalProjectionOnto_eq_zero_iff.mp
    exact congrArg (fun t : Representation.IntertwiningMap P.toRepresentation Q.toRepresentation => t ⟨x,hx⟩) hz
end AppendixA3
open AppendixA3

theorem solution {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (R : Representation ℂ G V) (hR : RepGQML.IsUnitaryRep R)
    (W U : Submodule ℂ V) (hW : IsInvariant R W) (hU : IsInvariant R U)
    (hWU : ∀ W₁ ≤ W, ∀ U₁ ≤ U, IsIrreducibleSub R W₁ → IsIrreducibleSub R U₁ →
      ¬ SubEquivalent R W₁ U₁) :
    U ≤ Wᗮ := by
  let P : Subrepresentation R := ⟨W, fun g _ hx => hW g _ hx⟩
  let Q : Subrepresentation R := ⟨U, fun g _ hx => hU g _ hx⟩
  obtain ⟨m,S,hs,hsup,_⟩ := exists_atom_family_aux hR _ P le_rfl
  obtain ⟨n,T,ht,htop,_⟩ := exists_atom_family_aux hR _ Q le_rfl
  change U ⟂ W
  apply Submodule.IsOrtho.symm
  change P.toSubmodule ⟂ Q.toSubmodule
  rw [← hsup, ← htop]
  apply Submodule.isOrtho_iSup_left.mpr
  intro i
  apply Submodule.isOrtho_iSup_right.mpr
  intro j
  apply atom_orth hR _ _ (hs i) (ht j)
  exact hWU _ (show (S i).toSubmodule ≤ P.toSubmodule by rw [← hsup]; exact le_iSup (fun k => (S k).toSubmodule) i) _ (show (T j).toSubmodule ≤ Q.toSubmodule by rw [← htop]; exact le_iSup (fun k => (T k).toSubmodule) j) (irred_sub (hs i)) (irred_sub (ht j))
