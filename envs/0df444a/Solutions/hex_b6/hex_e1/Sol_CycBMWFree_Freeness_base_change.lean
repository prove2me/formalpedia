-- Prove2me | solution 1 for CycBMWFree.Freeness.base_change
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:05:47.033675+00:00
-- url     : https://prove2.me/submissions/39897727-2fca-4d01-9d7b-775872a769da

import Mathlib
import Definitions.hex_5b.hex_19.Def_CycBMWFree_Freeness_Setting

noncomputable section
open scoped BigOperators

open CycBMWFree.Freeness
open QAlgorithms.Papers.Independent.Support21.P14

namespace P2M_b6e114c4

lemma exists_sign {S S' : Type*} [CommRing S] [CommRing S'] {r : ℕ}
    (P : GroundParameters S r) (P' : GroundParameters S' r) (φ : S →+* S')
    (hφ : IsGroundRingMorphism P P' φ) :
    ∃ ε : S', ε * ε = 1 ∧ φ (P.rho : S) = ε * (P'.rho : S') ∧
      φ ((P.rho⁻¹ : Sˣ) : S) = ε * ((P'.rho⁻¹ : S'ˣ) : S') ∧
      φ ((P.q : S) - ((P.q⁻¹ : Sˣ) : S)) = ε * ((P'.q : S') - ((P'.q⁻¹ : S'ˣ) : S')) := by
  have h1 : φ ((P.rho⁻¹ : Sˣ) : S) * φ (P.rho : S) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  have h2 : φ ((P.q⁻¹ : Sˣ) : S) * φ (P.q : S) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  have h3' : (P'.rho : S') * ((P'.rho⁻¹ : S'ˣ) : S') = 1 := Units.mul_inv _
  have h4' : (P'.q : S') * ((P'.q⁻¹ : S'ˣ) : S') = 1 := Units.mul_inv _
  rw [map_sub]
  obtain ⟨hφ1, -, -⟩ := hφ
  generalize φ (P.rho : S) = a at *
  generalize φ ((P.rho⁻¹ : Sˣ) : S) = ai at *
  generalize (P'.rho : S') = b at *
  generalize ((P'.rho⁻¹ : S'ˣ) : S') = bi at *
  generalize φ (P.q : S) = c at *
  generalize φ ((P.q⁻¹ : Sˣ) : S) = ci at *
  generalize (P'.q : S') = d at *
  generalize ((P'.q⁻¹ : S'ˣ) : S') = di at *
  rcases hφ1 with ⟨hr, hq | hq⟩ | ⟨hr, hq | hq⟩
  · refine ⟨1, by ring, by linear_combination hr, ?_, ?_⟩
    · linear_combination bi * h1 - ai * h3' - ai * bi * hr
    · linear_combination hq - di * h2 + ci * h4' + ci * di * hq
  · refine ⟨1, by ring, by linear_combination hr, ?_, ?_⟩
    · linear_combination bi * h1 - ai * h3' - ai * bi * hr
    · linear_combination hq + ci * h4' + d * h2 - d * ci * hq
  · refine ⟨-1, by ring, by linear_combination hr, ?_, ?_⟩
    · linear_combination -ai * h3' - bi * h1 + ai * bi * hr
    · linear_combination hq + ci * h4' + di * h2 - ci * di * hq
  · refine ⟨-1, by ring, by linear_combination hr, ?_, ?_⟩
    · linear_combination -ai * h3' - bi * h1 + ai * bi * hr
    · linear_combination hq + ci * h4' - d * h2 + d * ci * hq

section Fwd
variable {S S' : Type*} [CommRing S] [CommRing S'] [Algebra S S'] {r : ℕ}
    (P : GroundParameters S r) (P' : GroundParameters S' r) (n : ℕ) (ε : S')

def fwdL : MultiplicativeBMWLetter n → BMW P' n
  | .g i b => ε • RingQuot.mkAlgHom S' (MultiplicativeBMWRel P' n) (FreeAlgebra.ι S' (.g i b))
  | .e i => RingQuot.mkAlgHom S' (MultiplicativeBMWRel P' n) (FreeAlgebra.ι S' (.e i))
  | .y i b => RingQuot.mkAlgHom S' (MultiplicativeBMWRel P' n) (FreeAlgebra.ι S' (.y i b))

def fwdF : FreeAlgebra S (MultiplicativeBMWLetter n) →ₐ[S] BMW P' n :=
  FreeAlgebra.lift S (fwdL P' n ε)

lemma fwdF_g (i : ℕ) (b : Bool) : fwdF P' n ε (freeG S n i b) =
    ε • RingQuot.mkAlgHom S' (MultiplicativeBMWRel P' n) (freeG S' n i b) := by
  unfold freeG; split_ifs <;> simp [fwdF, fwdL]

lemma fwdF_e (i : ℕ) : fwdF P' n ε (multiplicativeFreeE S n i) =
    RingQuot.mkAlgHom S' (MultiplicativeBMWRel P' n) (multiplicativeFreeE S' n i) := by
  unfold multiplicativeFreeE; split_ifs <;> simp [fwdF, fwdL]

lemma fwdF_y (b : Bool) : fwdF P' n ε (multiplicativeFreeY S n b) =
    RingQuot.mkAlgHom S' (MultiplicativeBMWRel P' n) (multiplicativeFreeY S' n b) := by
  unfold multiplicativeFreeY; split_ifs <;> simp [fwdF, fwdL]

lemma fwdF_alg (s : S) : fwdF P' n ε (algebraMap S (FreeAlgebra S (MultiplicativeBMWLetter n)) s) =
    algebraMap S' (BMW P' n) (algebraMap S S' s) := by
  rw [AlgHom.commutes, IsScalarTower.algebraMap_apply S S' (BMW P' n)]

lemma fwdF_sub (a b : FreeAlgebra S (MultiplicativeBMWLetter n)) :
    fwdF P' n ε (a - b) = fwdF P' n ε a - fwdF P' n ε b := map_sub _ _ _

lemma mk_sub (a b : FreeAlgebra S' (MultiplicativeBMWLetter n)) :
    RingQuot.mkAlgHom S' (MultiplicativeBMWRel P' n) (a - b) =
      RingQuot.mkAlgHom S' (MultiplicativeBMWRel P' n) a -
      RingQuot.mkAlgHom S' (MultiplicativeBMWRel P' n) b := map_sub _ _ _

lemma fwdF_rel (hε : ε * ε = 1) (hρ : algebraMap S S' (P.rho : S) = ε * (P'.rho : S'))
    (hρi : algebraMap S S' ((P.rho⁻¹ : Sˣ) : S) = ε * ((P'.rho⁻¹ : S'ˣ) : S'))
    (hq : algebraMap S S' ((P.q : S) - ((P.q⁻¹ : Sˣ) : S)) =
      ε * ((P'.q : S') - ((P'.q⁻¹ : S'ˣ) : S')))
    (hδ : ∀ j, algebraMap S S' (P.delta j) = P'.delta j)
    (hu : ∀ i, algebraMap S S' (P.u i : S) = (P'.u i : S')) :
    ∀ ⦃a b⦄, MultiplicativeBMWRel P n a b → fwdF P' n ε a = fwdF P' n ε b := by
  have key : ∀ (c : S') {a b : FreeAlgebra S (MultiplicativeBMWLetter n)}
      {a' b' : FreeAlgebra S' (MultiplicativeBMWLetter n)}, MultiplicativeBMWRel P' n a' b' →
      fwdF P' n ε a = c • RingQuot.mkAlgHom S' (MultiplicativeBMWRel P' n) a' →
      fwdF P' n ε b = c • RingQuot.mkAlgHom S' (MultiplicativeBMWRel P' n) b' →
      fwdF P' n ε a = fwdF P' n ε b := by
    intro c a b a' b' h ha hb; rw [ha, hb, RingQuot.mkAlgHom_rel S' h]
  have hε' : ∀ x : S', ε * (ε * x) = x := fun x => by rw [← mul_assoc, hε, one_mul]
  have hSalg : ∀ s : S, algebraMap S (BMW P' n) s = algebraMap S' (BMW P' n) (algebraMap S S' s) :=
    fun s => IsScalarTower.algebraMap_apply S S' (BMW P' n) s
  intro a b h
  cases h with
  | braid h =>
    cases h with
    | gInvL i hi => refine key 1 (.braid (.gInvL i hi)) ?_ ?_ <;>
      (try simp only [map_mul, map_one, map_zero, map_pow, fwdF_sub, mk_sub, fwdF_g, fwdF_e,
        fwdF_y, fwdF_alg, AlgHom.commutes, hSalg, map_list_prod, List.map_ofFn, Function.comp_def]) <;>
      (try simp only [hρ, hρi, hq, hδ, hu, ← Algebra.smul_def, smul_mul_assoc,
        mul_smul_comm, smul_smul, smul_sub, hε, hε', one_smul, mul_one, one_mul, smul_zero])
    | gInvR i hi => refine key 1 (.braid (.gInvR i hi)) ?_ ?_ <;>
      (try simp only [map_mul, map_one, map_zero, map_pow, fwdF_sub, mk_sub, fwdF_g, fwdF_e,
        fwdF_y, fwdF_alg, AlgHom.commutes, hSalg, map_list_prod, List.map_ofFn, Function.comp_def]) <;>
      (try simp only [hρ, hρi, hq, hδ, hu, ← Algebra.smul_def, smul_mul_assoc,
        mul_smul_comm, smul_smul, smul_sub, hε, hε', one_smul, mul_one, one_mul, smul_zero])
    | yInvL hn => refine key 1 (.braid (.yInvL hn)) ?_ ?_ <;>
      (try simp only [map_mul, map_one, map_zero, map_pow, fwdF_sub, mk_sub, fwdF_g, fwdF_e,
        fwdF_y, fwdF_alg, AlgHom.commutes, hSalg, map_list_prod, List.map_ofFn, Function.comp_def]) <;>
      (try simp only [hρ, hρi, hq, hδ, hu, ← Algebra.smul_def, smul_mul_assoc,
        mul_smul_comm, smul_smul, smul_sub, hε, hε', one_smul, mul_one, one_mul, smul_zero])
    | yInvR hn => refine key 1 (.braid (.yInvR hn)) ?_ ?_ <;>
      (try simp only [map_mul, map_one, map_zero, map_pow, fwdF_sub, mk_sub, fwdF_g, fwdF_e,
        fwdF_y, fwdF_alg, AlgHom.commutes, hSalg, map_list_prod, List.map_ofFn, Function.comp_def]) <;>
      (try simp only [hρ, hρi, hq, hδ, hu, ← Algebra.smul_def, smul_mul_assoc,
        mul_smul_comm, smul_smul, smul_sub, hε, hε', one_smul, mul_one, one_mul, smul_zero])
    | braid i hi => refine key ε (.braid (.braid i hi)) ?_ ?_ <;>
      (try simp only [map_mul, map_one, map_zero, map_pow, fwdF_sub, mk_sub, fwdF_g, fwdF_e,
        fwdF_y, fwdF_alg, AlgHom.commutes, hSalg, map_list_prod, List.map_ofFn, Function.comp_def]) <;>
      (try simp only [hρ, hρi, hq, hδ, hu, ← Algebra.smul_def, smul_mul_assoc,
        mul_smul_comm, smul_smul, smul_sub, hε, hε', one_smul, mul_one, one_mul, smul_zero])
    | far i j hi hj hd => refine key 1 (.braid (.far i j hi hj hd)) ?_ ?_ <;>
      (try simp only [map_mul, map_one, map_zero, map_pow, fwdF_sub, mk_sub, fwdF_g, fwdF_e,
        fwdF_y, fwdF_alg, AlgHom.commutes, hSalg, map_list_prod, List.map_ofFn, Function.comp_def]) <;>
      (try simp only [hρ, hρi, hq, hδ, hu, ← Algebra.smul_def, smul_mul_assoc,
        mul_smul_comm, smul_smul, smul_sub, hε, hε', one_smul, mul_one, one_mul, smul_zero])
    | affine hn => refine key 1 (.braid (.affine hn)) ?_ ?_ <;>
      (try simp only [map_mul, map_one, map_zero, map_pow, fwdF_sub, mk_sub, fwdF_g, fwdF_e,
        fwdF_y, fwdF_alg, AlgHom.commutes, hSalg, map_list_prod, List.map_ofFn, Function.comp_def]) <;>
      (try simp only [hρ, hρi, hq, hδ, hu, ← Algebra.smul_def, smul_mul_assoc,
        mul_smul_comm, smul_smul, smul_sub, hε, hε', one_smul, mul_one, one_mul, smul_zero])
    | yFar j hj hpos => refine key ε (.braid (.yFar j hj hpos)) ?_ ?_ <;>
      (try simp only [map_mul, map_one, map_zero, map_pow, fwdF_sub, mk_sub, fwdF_g, fwdF_e,
        fwdF_y, fwdF_alg, AlgHom.commutes, hSalg, map_list_prod, List.map_ofFn, Function.comp_def]) <;>
      (try simp only [hρ, hρi, hq, hδ, hu, ← Algebra.smul_def, smul_mul_assoc,
        mul_smul_comm, smul_smul, smul_sub, hε, hε', one_smul, mul_one, one_mul, smul_zero])
    | cyclotomic hn => refine key 1 (.braid (.cyclotomic hn)) ?_ ?_ <;>
      (try simp only [map_mul, map_one, map_zero, map_pow, fwdF_sub, mk_sub, fwdF_g, fwdF_e,
        fwdF_y, fwdF_alg, AlgHom.commutes, hSalg, map_list_prod, List.map_ofFn, Function.comp_def]) <;>
      (try simp only [hρ, hρi, hq, hδ, hu, ← Algebra.smul_def, smul_mul_assoc,
        mul_smul_comm, smul_smul, smul_sub, hε, hε', one_smul, mul_one, one_mul, smul_zero])
  | idempotent i hi => refine key 1 (.idempotent i hi) ?_ ?_ <;>
      (try simp only [map_mul, map_one, map_zero, map_pow, fwdF_sub, mk_sub, fwdF_g, fwdF_e,
        fwdF_y, fwdF_alg, AlgHom.commutes, hSalg, map_list_prod, List.map_ofFn, Function.comp_def]) <;>
      (try simp only [hρ, hρi, hq, hδ, hu, ← Algebra.smul_def, smul_mul_assoc,
        mul_smul_comm, smul_smul, smul_sub, hε, hε', one_smul, mul_one, one_mul, smul_zero])
  | geFar i j hi hj hd => refine key ε (.geFar i j hi hj hd) ?_ ?_ <;>
      (try simp only [map_mul, map_one, map_zero, map_pow, fwdF_sub, mk_sub, fwdF_g, fwdF_e,
        fwdF_y, fwdF_alg, AlgHom.commutes, hSalg, map_list_prod, List.map_ofFn, Function.comp_def]) <;>
      (try simp only [hρ, hρi, hq, hδ, hu, ← Algebra.smul_def, smul_mul_assoc,
        mul_smul_comm, smul_smul, smul_sub, hε, hε', one_smul, mul_one, one_mul, smul_zero])
  | eeFar i j hi hj hd => refine key 1 (.eeFar i j hi hj hd) ?_ ?_ <;>
      (try simp only [map_mul, map_one, map_zero, map_pow, fwdF_sub, mk_sub, fwdF_g, fwdF_e,
        fwdF_y, fwdF_alg, AlgHom.commutes, hSalg, map_list_prod, List.map_ofFn, Function.comp_def]) <;>
      (try simp only [hρ, hρi, hq, hδ, hu, ← Algebra.smul_def, smul_mul_assoc,
        mul_smul_comm, smul_smul, smul_sub, hε, hε', one_smul, mul_one, one_mul, smul_zero])
  | yeFar j hj hpos => refine key 1 (.yeFar j hj hpos) ?_ ?_ <;>
      (try simp only [map_mul, map_one, map_zero, map_pow, fwdF_sub, mk_sub, fwdF_g, fwdF_e,
        fwdF_y, fwdF_alg, AlgHom.commutes, hSalg, map_list_prod, List.map_ofFn, Function.comp_def]) <;>
      (try simp only [hρ, hρi, hq, hδ, hu, ← Algebra.smul_def, smul_mul_assoc,
        mul_smul_comm, smul_smul, smul_sub, hε, hε', one_smul, mul_one, one_mul, smul_zero])
  | tripleE i j hi hj hd => refine key 1 (.tripleE i j hi hj hd) ?_ ?_ <;>
      (try simp only [map_mul, map_one, map_zero, map_pow, fwdF_sub, mk_sub, fwdF_g, fwdF_e,
        fwdF_y, fwdF_alg, AlgHom.commutes, hSalg, map_list_prod, List.map_ofFn, Function.comp_def]) <;>
      (try simp only [hρ, hρi, hq, hδ, hu, ← Algebra.smul_def, smul_mul_assoc,
        mul_smul_comm, smul_smul, smul_sub, hε, hε', one_smul, mul_one, one_mul, smul_zero])
  | tangleL i j hi hj hd => refine key 1 (.tangleL i j hi hj hd) ?_ ?_ <;>
      (try simp only [map_mul, map_one, map_zero, map_pow, fwdF_sub, mk_sub, fwdF_g, fwdF_e,
        fwdF_y, fwdF_alg, AlgHom.commutes, hSalg, map_list_prod, List.map_ofFn, Function.comp_def]) <;>
      (try simp only [hρ, hρi, hq, hδ, hu, ← Algebra.smul_def, smul_mul_assoc,
        mul_smul_comm, smul_smul, smul_sub, hε, hε', one_smul, mul_one, one_mul, smul_zero])
  | tangleR i j hi hj hd => refine key 1 (.tangleR i j hi hj hd) ?_ ?_ <;>
      (try simp only [map_mul, map_one, map_zero, map_pow, fwdF_sub, mk_sub, fwdF_g, fwdF_e,
        fwdF_y, fwdF_alg, AlgHom.commutes, hSalg, map_list_prod, List.map_ofFn, Function.comp_def]) <;>
      (try simp only [hρ, hρi, hq, hδ, hu, ← Algebra.smul_def, smul_mul_assoc,
        mul_smul_comm, smul_smul, smul_sub, hε, hε', one_smul, mul_one, one_mul, smul_zero])
  | delta j hj hn => refine key 1 (.delta j hj hn) ?_ ?_ <;>
      (try simp only [map_mul, map_one, map_zero, map_pow, fwdF_sub, mk_sub, fwdF_g, fwdF_e,
        fwdF_y, fwdF_alg, AlgHom.commutes, hSalg, map_list_prod, List.map_ofFn, Function.comp_def]) <;>
      (try simp only [hρ, hρi, hq, hδ, hu, ← Algebra.smul_def, smul_mul_assoc,
        mul_smul_comm, smul_smul, smul_sub, hε, hε', one_smul, mul_one, one_mul, smul_zero])
  | skein i hi => refine key ε (.skein i hi) ?_ ?_ <;>
      (try simp only [map_mul, map_one, map_zero, map_pow, fwdF_sub, mk_sub, fwdF_g, fwdF_e,
        fwdF_y, fwdF_alg, AlgHom.commutes, hSalg, map_list_prod, List.map_ofFn, Function.comp_def]) <;>
      (try simp only [hρ, hρi, hq, hδ, hu, ← Algebra.smul_def, smul_mul_assoc,
        mul_smul_comm, smul_smul, smul_sub, hε, hε', one_smul, mul_one, one_mul, smul_zero])
  | untwistL i hi => refine key ε (.untwistL i hi) ?_ ?_ <;>
      (try simp only [map_mul, map_one, map_zero, map_pow, fwdF_sub, mk_sub, fwdF_g, fwdF_e,
        fwdF_y, fwdF_alg, AlgHom.commutes, hSalg, map_list_prod, List.map_ofFn, Function.comp_def]) <;>
      (try simp only [hρ, hρi, hq, hδ, hu, ← Algebra.smul_def, smul_mul_assoc,
        mul_smul_comm, smul_smul, smul_sub, hε, hε', one_smul, mul_one, one_mul, smul_zero])
  | untwistR i hi => refine key ε (.untwistR i hi) ?_ ?_ <;>
      (try simp only [map_mul, map_one, map_zero, map_pow, fwdF_sub, mk_sub, fwdF_g, fwdF_e,
        fwdF_y, fwdF_alg, AlgHom.commutes, hSalg, map_list_prod, List.map_ofFn, Function.comp_def]) <;>
      (try simp only [hρ, hρi, hq, hδ, hu, ← Algebra.smul_def, smul_mul_assoc,
        mul_smul_comm, smul_smul, smul_sub, hε, hε', one_smul, mul_one, one_mul, smul_zero])
  | untwistAdjacent i j hi hj hd => refine key ε (.untwistAdjacent i j hi hj hd) ?_ ?_ <;>
      (try simp only [map_mul, map_one, map_zero, map_pow, fwdF_sub, mk_sub, fwdF_g, fwdF_e,
        fwdF_y, fwdF_alg, AlgHom.commutes, hSalg, map_list_prod, List.map_ofFn, Function.comp_def]) <;>
      (try simp only [hρ, hρi, hq, hδ, hu, ← Algebra.smul_def, smul_mul_assoc,
        mul_smul_comm, smul_smul, smul_sub, hε, hε', one_smul, mul_one, one_mul, smul_zero])
  | unwrapL hn => refine key ε (.unwrapL hn) ?_ ?_ <;>
      (try simp only [map_mul, map_one, map_zero, map_pow, fwdF_sub, mk_sub, fwdF_g, fwdF_e,
        fwdF_y, fwdF_alg, AlgHom.commutes, hSalg, map_list_prod, List.map_ofFn, Function.comp_def]) <;>
      (try simp only [hρ, hρi, hq, hδ, hu, ← Algebra.smul_def, smul_mul_assoc,
        mul_smul_comm, smul_smul, smul_sub, hε, hε', one_smul, mul_one, one_mul, smul_zero])
  | unwrapR hn => refine key ε (.unwrapR hn) ?_ ?_ <;>
      (try simp only [map_mul, map_one, map_zero, map_pow, fwdF_sub, mk_sub, fwdF_g, fwdF_e,
        fwdF_y, fwdF_alg, AlgHom.commutes, hSalg, map_list_prod, List.map_ofFn, Function.comp_def]) <;>
      (try simp only [hρ, hρi, hq, hδ, hu, ← Algebra.smul_def, smul_mul_assoc,
        mul_smul_comm, smul_smul, smul_sub, hε, hε', one_smul, mul_one, one_mul, smul_zero])

end Fwd

section Bwd
variable {S S' : Type*} [CommRing S] [CommRing S'] [Algebra S S'] {r : ℕ}
    (P : GroundParameters S r) (P' : GroundParameters S' r) (n : ℕ) (ε : S')

open TensorProduct Algebra.TensorProduct

def bwdL : MultiplicativeBMWLetter n → S' ⊗[S] BMW P n
  | .g i b => ε • includeRight (RingQuot.mkAlgHom S (MultiplicativeBMWRel P n) (FreeAlgebra.ι S (.g i b)))
  | .e i => includeRight (RingQuot.mkAlgHom S (MultiplicativeBMWRel P n) (FreeAlgebra.ι S (.e i)))
  | .y i b => includeRight (RingQuot.mkAlgHom S (MultiplicativeBMWRel P n) (FreeAlgebra.ι S (.y i b)))

def bwdF : FreeAlgebra S' (MultiplicativeBMWLetter n) →ₐ[S'] S' ⊗[S] BMW P n :=
  FreeAlgebra.lift S' (bwdL P n ε)

lemma bwdF_g (i : ℕ) (b : Bool) : bwdF P n ε (freeG S' n i b) =
    ε • includeRight (RingQuot.mkAlgHom S (MultiplicativeBMWRel P n) (freeG S n i b)) := by
  unfold freeG; split_ifs <;> simp [bwdF, bwdL]

lemma bwdF_e (i : ℕ) : bwdF P n ε (multiplicativeFreeE S' n i) =
    includeRight (RingQuot.mkAlgHom S (MultiplicativeBMWRel P n) (multiplicativeFreeE S n i)) := by
  unfold multiplicativeFreeE; split_ifs <;> simp [bwdF, bwdL]

lemma bwdF_y (b : Bool) : bwdF P n ε (multiplicativeFreeY S' n b) =
    includeRight (RingQuot.mkAlgHom S (MultiplicativeBMWRel P n) (multiplicativeFreeY S n b)) := by
  unfold multiplicativeFreeY; split_ifs <;> simp [bwdF, bwdL]

lemma bwdF_sub (a b : FreeAlgebra S' (MultiplicativeBMWLetter n)) :
    bwdF P n ε (a - b) = bwdF P n ε a - bwdF P n ε b := map_sub _ _ _

lemma mkS_sub (a b : FreeAlgebra S (MultiplicativeBMWLetter n)) :
    RingQuot.mkAlgHom S (MultiplicativeBMWRel P n) (a - b) =
      RingQuot.mkAlgHom S (MultiplicativeBMWRel P n) a -
      RingQuot.mkAlgHom S (MultiplicativeBMWRel P n) b := map_sub _ _ _

lemma iR_sub (a b : BMW P n) :
    (includeRight (a - b) : S' ⊗[S] BMW P n) = includeRight a - includeRight b := map_sub _ _ _

lemma bwdF_rel (hε : ε * ε = 1) (hρ : algebraMap S S' (P.rho : S) = ε * (P'.rho : S'))
    (hρi : algebraMap S S' ((P.rho⁻¹ : Sˣ) : S) = ε * ((P'.rho⁻¹ : S'ˣ) : S'))
    (hq : algebraMap S S' ((P.q : S) - ((P.q⁻¹ : Sˣ) : S)) =
      ε * ((P'.q : S') - ((P'.q⁻¹ : S'ˣ) : S')))
    (hδ : ∀ j, algebraMap S S' (P.delta j) = P'.delta j)
    (hu : ∀ i, algebraMap S S' (P.u i : S) = (P'.u i : S')) :
    ∀ ⦃a b⦄, MultiplicativeBMWRel P' n a b → bwdF P n ε a = bwdF P n ε b := by
  have key : ∀ (c : S') {a' b' : FreeAlgebra S' (MultiplicativeBMWLetter n)}
      {a b : FreeAlgebra S (MultiplicativeBMWLetter n)}, MultiplicativeBMWRel P n a b →
      bwdF P n ε a' = c • includeRight (RingQuot.mkAlgHom S (MultiplicativeBMWRel P n) a) →
      bwdF P n ε b' = c • includeRight (RingQuot.mkAlgHom S (MultiplicativeBMWRel P n) b) →
      bwdF P n ε a' = bwdF P n ε b' := by
    intro c a' b' a b h ha hb; rw [ha, hb, RingQuot.mkAlgHom_rel S h]
  have hε' : ∀ x : S', ε * (ε * x) = x := fun x => by rw [← mul_assoc, hε, one_mul]
  have hSalg : ∀ s : S, algebraMap S (S' ⊗[S] BMW P n) s =
      algebraMap S' (S' ⊗[S] BMW P n) (algebraMap S S' s) :=
    fun s => IsScalarTower.algebraMap_apply S S' (S' ⊗[S] BMW P n) s
  intro a b h
  cases h with
  | braid h =>
    cases h with
    | gInvL i hi => refine key 1 (.braid (.gInvL i hi)) ?_ ?_ <;>
      (try simp only [map_mul, map_one, map_zero, map_pow, bwdF_sub, mkS_sub, iR_sub, bwdF_g, bwdF_e,
        bwdF_y, AlgHom.commutes, hSalg, map_list_prod, List.map_ofFn, Function.comp_def]) <;>
      (try simp only [hρ, hρi, hq, hδ, hu, ← Algebra.smul_def, smul_mul_assoc,
        mul_smul_comm, smul_smul, smul_sub, hε, hε', one_smul, mul_one, one_mul, smul_zero])
    | gInvR i hi => refine key 1 (.braid (.gInvR i hi)) ?_ ?_ <;>
      (try simp only [map_mul, map_one, map_zero, map_pow, bwdF_sub, mkS_sub, iR_sub, bwdF_g, bwdF_e,
        bwdF_y, AlgHom.commutes, hSalg, map_list_prod, List.map_ofFn, Function.comp_def]) <;>
      (try simp only [hρ, hρi, hq, hδ, hu, ← Algebra.smul_def, smul_mul_assoc,
        mul_smul_comm, smul_smul, smul_sub, hε, hε', one_smul, mul_one, one_mul, smul_zero])
    | yInvL hn => refine key 1 (.braid (.yInvL hn)) ?_ ?_ <;>
      (try simp only [map_mul, map_one, map_zero, map_pow, bwdF_sub, mkS_sub, iR_sub, bwdF_g, bwdF_e,
        bwdF_y, AlgHom.commutes, hSalg, map_list_prod, List.map_ofFn, Function.comp_def]) <;>
      (try simp only [hρ, hρi, hq, hδ, hu, ← Algebra.smul_def, smul_mul_assoc,
        mul_smul_comm, smul_smul, smul_sub, hε, hε', one_smul, mul_one, one_mul, smul_zero])
    | yInvR hn => refine key 1 (.braid (.yInvR hn)) ?_ ?_ <;>
      (try simp only [map_mul, map_one, map_zero, map_pow, bwdF_sub, mkS_sub, iR_sub, bwdF_g, bwdF_e,
        bwdF_y, AlgHom.commutes, hSalg, map_list_prod, List.map_ofFn, Function.comp_def]) <;>
      (try simp only [hρ, hρi, hq, hδ, hu, ← Algebra.smul_def, smul_mul_assoc,
        mul_smul_comm, smul_smul, smul_sub, hε, hε', one_smul, mul_one, one_mul, smul_zero])
    | braid i hi => refine key ε (.braid (.braid i hi)) ?_ ?_ <;>
      (try simp only [map_mul, map_one, map_zero, map_pow, bwdF_sub, mkS_sub, iR_sub, bwdF_g, bwdF_e,
        bwdF_y, AlgHom.commutes, hSalg, map_list_prod, List.map_ofFn, Function.comp_def]) <;>
      (try simp only [hρ, hρi, hq, hδ, hu, ← Algebra.smul_def, smul_mul_assoc,
        mul_smul_comm, smul_smul, smul_sub, hε, hε', one_smul, mul_one, one_mul, smul_zero])
    | far i j hi hj hd => refine key 1 (.braid (.far i j hi hj hd)) ?_ ?_ <;>
      (try simp only [map_mul, map_one, map_zero, map_pow, bwdF_sub, mkS_sub, iR_sub, bwdF_g, bwdF_e,
        bwdF_y, AlgHom.commutes, hSalg, map_list_prod, List.map_ofFn, Function.comp_def]) <;>
      (try simp only [hρ, hρi, hq, hδ, hu, ← Algebra.smul_def, smul_mul_assoc,
        mul_smul_comm, smul_smul, smul_sub, hε, hε', one_smul, mul_one, one_mul, smul_zero])
    | affine hn => refine key 1 (.braid (.affine hn)) ?_ ?_ <;>
      (try simp only [map_mul, map_one, map_zero, map_pow, bwdF_sub, mkS_sub, iR_sub, bwdF_g, bwdF_e,
        bwdF_y, AlgHom.commutes, hSalg, map_list_prod, List.map_ofFn, Function.comp_def]) <;>
      (try simp only [hρ, hρi, hq, hδ, hu, ← Algebra.smul_def, smul_mul_assoc,
        mul_smul_comm, smul_smul, smul_sub, hε, hε', one_smul, mul_one, one_mul, smul_zero])
    | yFar j hj hpos => refine key ε (.braid (.yFar j hj hpos)) ?_ ?_ <;>
      (try simp only [map_mul, map_one, map_zero, map_pow, bwdF_sub, mkS_sub, iR_sub, bwdF_g, bwdF_e,
        bwdF_y, AlgHom.commutes, hSalg, map_list_prod, List.map_ofFn, Function.comp_def]) <;>
      (try simp only [hρ, hρi, hq, hδ, hu, ← Algebra.smul_def, smul_mul_assoc,
        mul_smul_comm, smul_smul, smul_sub, hε, hε', one_smul, mul_one, one_mul, smul_zero])
    | cyclotomic hn => refine key 1 (.braid (.cyclotomic hn)) ?_ ?_ <;>
      (try simp only [map_mul, map_one, map_zero, map_pow, bwdF_sub, mkS_sub, iR_sub, bwdF_g, bwdF_e,
        bwdF_y, AlgHom.commutes, hSalg, map_list_prod, List.map_ofFn, Function.comp_def]) <;>
      (try simp only [hρ, hρi, hq, hδ, hu, ← Algebra.smul_def, smul_mul_assoc,
        mul_smul_comm, smul_smul, smul_sub, hε, hε', one_smul, mul_one, one_mul, smul_zero])
  | idempotent i hi => refine key 1 (.idempotent i hi) ?_ ?_ <;>
      (try simp only [map_mul, map_one, map_zero, map_pow, bwdF_sub, mkS_sub, iR_sub, bwdF_g, bwdF_e,
        bwdF_y, AlgHom.commutes, hSalg, map_list_prod, List.map_ofFn, Function.comp_def]) <;>
      (try simp only [hρ, hρi, hq, hδ, hu, ← Algebra.smul_def, smul_mul_assoc,
        mul_smul_comm, smul_smul, smul_sub, hε, hε', one_smul, mul_one, one_mul, smul_zero])
  | geFar i j hi hj hd => refine key ε (.geFar i j hi hj hd) ?_ ?_ <;>
      (try simp only [map_mul, map_one, map_zero, map_pow, bwdF_sub, mkS_sub, iR_sub, bwdF_g, bwdF_e,
        bwdF_y, AlgHom.commutes, hSalg, map_list_prod, List.map_ofFn, Function.comp_def]) <;>
      (try simp only [hρ, hρi, hq, hδ, hu, ← Algebra.smul_def, smul_mul_assoc,
        mul_smul_comm, smul_smul, smul_sub, hε, hε', one_smul, mul_one, one_mul, smul_zero])
  | eeFar i j hi hj hd => refine key 1 (.eeFar i j hi hj hd) ?_ ?_ <;>
      (try simp only [map_mul, map_one, map_zero, map_pow, bwdF_sub, mkS_sub, iR_sub, bwdF_g, bwdF_e,
        bwdF_y, AlgHom.commutes, hSalg, map_list_prod, List.map_ofFn, Function.comp_def]) <;>
      (try simp only [hρ, hρi, hq, hδ, hu, ← Algebra.smul_def, smul_mul_assoc,
        mul_smul_comm, smul_smul, smul_sub, hε, hε', one_smul, mul_one, one_mul, smul_zero])
  | yeFar j hj hpos => refine key 1 (.yeFar j hj hpos) ?_ ?_ <;>
      (try simp only [map_mul, map_one, map_zero, map_pow, bwdF_sub, mkS_sub, iR_sub, bwdF_g, bwdF_e,
        bwdF_y, AlgHom.commutes, hSalg, map_list_prod, List.map_ofFn, Function.comp_def]) <;>
      (try simp only [hρ, hρi, hq, hδ, hu, ← Algebra.smul_def, smul_mul_assoc,
        mul_smul_comm, smul_smul, smul_sub, hε, hε', one_smul, mul_one, one_mul, smul_zero])
  | tripleE i j hi hj hd => refine key 1 (.tripleE i j hi hj hd) ?_ ?_ <;>
      (try simp only [map_mul, map_one, map_zero, map_pow, bwdF_sub, mkS_sub, iR_sub, bwdF_g, bwdF_e,
        bwdF_y, AlgHom.commutes, hSalg, map_list_prod, List.map_ofFn, Function.comp_def]) <;>
      (try simp only [hρ, hρi, hq, hδ, hu, ← Algebra.smul_def, smul_mul_assoc,
        mul_smul_comm, smul_smul, smul_sub, hε, hε', one_smul, mul_one, one_mul, smul_zero])
  | tangleL i j hi hj hd => refine key 1 (.tangleL i j hi hj hd) ?_ ?_ <;>
      (try simp only [map_mul, map_one, map_zero, map_pow, bwdF_sub, mkS_sub, iR_sub, bwdF_g, bwdF_e,
        bwdF_y, AlgHom.commutes, hSalg, map_list_prod, List.map_ofFn, Function.comp_def]) <;>
      (try simp only [hρ, hρi, hq, hδ, hu, ← Algebra.smul_def, smul_mul_assoc,
        mul_smul_comm, smul_smul, smul_sub, hε, hε', one_smul, mul_one, one_mul, smul_zero])
  | tangleR i j hi hj hd => refine key 1 (.tangleR i j hi hj hd) ?_ ?_ <;>
      (try simp only [map_mul, map_one, map_zero, map_pow, bwdF_sub, mkS_sub, iR_sub, bwdF_g, bwdF_e,
        bwdF_y, AlgHom.commutes, hSalg, map_list_prod, List.map_ofFn, Function.comp_def]) <;>
      (try simp only [hρ, hρi, hq, hδ, hu, ← Algebra.smul_def, smul_mul_assoc,
        mul_smul_comm, smul_smul, smul_sub, hε, hε', one_smul, mul_one, one_mul, smul_zero])
  | delta j hj hn => refine key 1 (.delta j hj hn) ?_ ?_ <;>
      (try simp only [map_mul, map_one, map_zero, map_pow, bwdF_sub, mkS_sub, iR_sub, bwdF_g, bwdF_e,
        bwdF_y, AlgHom.commutes, hSalg, map_list_prod, List.map_ofFn, Function.comp_def]) <;>
      (try simp only [hρ, hρi, hq, hδ, hu, ← Algebra.smul_def, smul_mul_assoc,
        mul_smul_comm, smul_smul, smul_sub, hε, hε', one_smul, mul_one, one_mul, smul_zero])
  | skein i hi => refine key ε (.skein i hi) ?_ ?_ <;>
      (try simp only [map_mul, map_one, map_zero, map_pow, bwdF_sub, mkS_sub, iR_sub, bwdF_g, bwdF_e,
        bwdF_y, AlgHom.commutes, hSalg, map_list_prod, List.map_ofFn, Function.comp_def]) <;>
      (try simp only [hρ, hρi, hq, hδ, hu, ← Algebra.smul_def, smul_mul_assoc,
        mul_smul_comm, smul_smul, smul_sub, hε, hε', one_smul, mul_one, one_mul, smul_zero])
  | untwistL i hi => refine key ε (.untwistL i hi) ?_ ?_ <;>
      (try simp only [map_mul, map_one, map_zero, map_pow, bwdF_sub, mkS_sub, iR_sub, bwdF_g, bwdF_e,
        bwdF_y, AlgHom.commutes, hSalg, map_list_prod, List.map_ofFn, Function.comp_def]) <;>
      (try simp only [hρ, hρi, hq, hδ, hu, ← Algebra.smul_def, smul_mul_assoc,
        mul_smul_comm, smul_smul, smul_sub, hε, hε', one_smul, mul_one, one_mul, smul_zero])
  | untwistR i hi => refine key ε (.untwistR i hi) ?_ ?_ <;>
      (try simp only [map_mul, map_one, map_zero, map_pow, bwdF_sub, mkS_sub, iR_sub, bwdF_g, bwdF_e,
        bwdF_y, AlgHom.commutes, hSalg, map_list_prod, List.map_ofFn, Function.comp_def]) <;>
      (try simp only [hρ, hρi, hq, hδ, hu, ← Algebra.smul_def, smul_mul_assoc,
        mul_smul_comm, smul_smul, smul_sub, hε, hε', one_smul, mul_one, one_mul, smul_zero])
  | untwistAdjacent i j hi hj hd => refine key ε (.untwistAdjacent i j hi hj hd) ?_ ?_ <;>
      (try simp only [map_mul, map_one, map_zero, map_pow, bwdF_sub, mkS_sub, iR_sub, bwdF_g, bwdF_e,
        bwdF_y, AlgHom.commutes, hSalg, map_list_prod, List.map_ofFn, Function.comp_def]) <;>
      (try simp only [hρ, hρi, hq, hδ, hu, ← Algebra.smul_def, smul_mul_assoc,
        mul_smul_comm, smul_smul, smul_sub, hε, hε', one_smul, mul_one, one_mul, smul_zero])
  | unwrapL hn => refine key ε (.unwrapL hn) ?_ ?_ <;>
      (try simp only [map_mul, map_one, map_zero, map_pow, bwdF_sub, mkS_sub, iR_sub, bwdF_g, bwdF_e,
        bwdF_y, AlgHom.commutes, hSalg, map_list_prod, List.map_ofFn, Function.comp_def]) <;>
      (try simp only [hρ, hρi, hq, hδ, hu, ← Algebra.smul_def, smul_mul_assoc,
        mul_smul_comm, smul_smul, smul_sub, hε, hε', one_smul, mul_one, one_mul, smul_zero])
  | unwrapR hn => refine key ε (.unwrapR hn) ?_ ?_ <;>
      (try simp only [map_mul, map_one, map_zero, map_pow, bwdF_sub, mkS_sub, iR_sub, bwdF_g, bwdF_e,
        bwdF_y, AlgHom.commutes, hSalg, map_list_prod, List.map_ofFn, Function.comp_def]) <;>
      (try simp only [hρ, hρi, hq, hδ, hu, ← Algebra.smul_def, smul_mul_assoc,
        mul_smul_comm, smul_smul, smul_sub, hε, hε', one_smul, mul_one, one_mul, smul_zero])

end Bwd

section Main
open TensorProduct Algebra.TensorProduct

variable {S S' : Type*} [CommRing S] [CommRing S'] [Algebra S S'] {r : ℕ}
    (P : GroundParameters S r) (P' : GroundParameters S' r) (n : ℕ)

theorem main (ε : S') (hε : ε * ε = 1) (hρ : algebraMap S S' (P.rho : S) = ε * (P'.rho : S'))
    (hρi : algebraMap S S' ((P.rho⁻¹ : Sˣ) : S) = ε * ((P'.rho⁻¹ : S'ˣ) : S'))
    (hq : algebraMap S S' ((P.q : S) - ((P.q⁻¹ : Sˣ) : S)) =
      ε * ((P'.q : S') - ((P'.q⁻¹ : S'ˣ) : S')))
    (hδ : ∀ j, algebraMap S S' (P.delta j) = P'.delta j)
    (hu : ∀ i, algebraMap S S' (P.u i : S) = (P'.u i : S')) :
    Nonempty (S' ⊗[S] BMW P n ≃ₐ[S'] BMW P' n) := by
  let F : S' ⊗[S] BMW P n →ₐ[S'] BMW P' n :=
    AlgHom.liftEquiv S S' (BMW P n) (BMW P' n)
      (RingQuot.liftAlgHom S ⟨fwdF P' n ε, fwdF_rel P P' n ε hε hρ hρi hq hδ hu⟩)
  let G : BMW P' n →ₐ[S'] S' ⊗[S] BMW P n :=
    RingQuot.liftAlgHom S' ⟨bwdF P n ε, bwdF_rel P P' n ε hε hρ hρi hq hδ hu⟩
  refine ⟨AlgEquiv.ofAlgHom F G ?_ ?_⟩
  · apply RingQuot.ringQuot_ext'
    apply FreeAlgebra.hom_ext
    funext x
    cases x <;> simp [F, G, fwdF, fwdL, bwdF, bwdL, smul_smul, hε]
  · apply Algebra.TensorProduct.ext_ring
    apply RingQuot.ringQuot_ext'
    apply FreeAlgebra.hom_ext
    funext x
    cases x <;> simp [F, G, fwdF, fwdL, bwdF, bwdL, smul_smul, hε]

end Main

end P2M_b6e114c4

theorem solution {S S' : Type*} [CommRing S] [CommRing S'] {r : ℕ}
    (P : GroundParameters S r) (P' : GroundParameters S' r) (φ : S →+* S')
    (hφ : IsGroundRingMorphism P P' φ) (n : ℕ) :
    letI := φ.toAlgebra
    Nonempty (TensorProduct S S' (BMW P n) ≃ₐ[S'] BMW P' n) := by
  letI := φ.toAlgebra
  obtain ⟨ε, hε, hρ, hρi, hq⟩ := P2M_b6e114c4.exists_sign P P' φ hφ
  exact P2M_b6e114c4.main P P' n ε hε hρ hρi hq hφ.2.1 hφ.2.2
