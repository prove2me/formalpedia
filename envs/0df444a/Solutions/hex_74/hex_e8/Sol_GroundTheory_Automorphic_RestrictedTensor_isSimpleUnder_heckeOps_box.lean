-- Prove2me | solution 1 for GroundTheory.Automorphic.RestrictedTensor.isSimpleUnder_heckeOps_box
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:59:52.869296+00:00
-- url     : https://prove2.me/submissions/fa232385-ec0e-49c8-a26c-7fce8587536e

import Mathlib
import Definitions.hex_79.hex_01.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_Smooth
import Definitions.hex_a5.hex_c4.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_Window
import Definitions.hex_45.hex_65.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_Irreducible
import Theorems.hex_56.hex_eb.Thm_GroundTheory_Automorphic_RestrictedTensor_lift_adjoin_heckeOps
import Theorems.hex_31.hex_63.Thm_GroundTheory_Automorphic_RestrictedTensor_adjoin_eq_top
import Theorems.hex_80.hex_17.Thm_GroundTheory_Automorphic_RestrictedTensor_isOpen_boxSubgroup
import Theorems.hex_c3.hex_8d.Thm_GroundTheory_Automorphic_RestrictedTensor_isSimpleUnder_heckeOps
import Theorems.hex_7b.hex_6d.Thm_GroundTheory_Automorphic_RestrictedTensor_le_range_windowEmbed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.RestrictedTensor
open PiTensorProduct Filter Function Module Set Topology
open scoped TensorProduct RestrictedProduct
variable {ι : Type*} {V : ι → Type*} [∀ v, AddCommGroup (V v)] [∀ v, Module ℂ (V v)]
variable {G : ι → Type*} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)]
  [∀ v, IsTopologicalGroup (G v)] [∀ v, LocallyCompactSpace (G v)] [∀ v, T2Space (G v)]
  [∀ v, TotallyDisconnectedSpace (G v)]
  {K : ∀ v, Subgroup (G v)} [hKo : Fact (∀ v, IsOpen (K v : Set (G v)))]
  [hKc : ∀ v, CompactSpace (K v)]
  {π : ∀ v, Representation ℂ (G v) (V v)} {ξ : ∀ v, V v}
namespace GroundTheory.Automorphic.RestrictedTensor
theorem _root_.solution (hπ : ∀ v, IsAdmissible (π v))
    (hirr : ∀ v, (π v).IsIrreducible) (hξ : ∀ᶠ v in cofinite, ξ v ∈ fixedVectors (π v) (K v))
    (hgel : ∀ᶠ v in cofinite, ∀ u ∈ fixedVectors (π v) (K v), ∃ c : ℂ, u = c • ξ v)
    {K' : ∀ v, Subgroup (G v)} (hK'c : ∀ v, IsCompact (K' v : Set (G v)))
    (hK'o : ∀ v, IsOpen (K' v : Set (G v))) (hK'e : ∀ᶠ v in cofinite, K' v = K v)
    (hne : fixedVectors (restrictedTensorRep π ξ hξ) (boxSubgroup K K') ≠ ⊥) :
    IsSimpleUnder (heckeOps (isSmooth_restrictedTensorRep (fun v => (hπ v).1) hξ)
      (isCompact_boxSubgroup_of_eq hK'c hK'e) (isOpen_boxSubgroup hK'o hK'e)) := by
  classical
  have hπs : ∀ v, IsSmooth (π v) := fun v => (hπ v).1
  set S : Finset ι := ((Filter.eventually_cofinite.1 ((hK'e.and hgel).and hξ))).toFinset
  have hS : ∀ v ∉ S, K' v = K v ∧ (∀ u ∈ fixedVectors (π v) (K v), ∃ c : ℂ, u = c • ξ v) ∧
      ξ v ∈ fixedVectors (π v) (K v) := fun v hv => by simpa [S] using hv
  have hSK : ∀ v ∉ S, K' v = K v := fun v hv => (hS v hv).1
  have hSξ : ∀ v ∉ S, ξ v ∈ fixedVectors (π v) (K v) := fun v hv => (hS v hv).2.2
  have hle := le_range_windowEmbed hπ hξ hK'c hK'o hK'e S hSK (fun v hv => (hS v hv).2.1) hSξ
  set J := windowEmbedFixed (π := π) (K' := K') hξ S hSK hSξ
  have hJ : Function.Surjective J := by
    intro t
    obtain ⟨s, hs⟩ := hle ⟨t, t.2, rfl⟩
    exact ⟨s, Subtype.ext (Subtype.ext hs)⟩
  refine ⟨Submodule.nontrivial_iff_ne_bot.2 hne, fun p hp => ?_⟩
  by_cases hp0 : p = ⊥
  · exact Or.inl hp0
  right
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp0
  obtain ⟨s, rfl⟩ := hJ z
  have hs0 : s ≠ 0 := by rintro rfl; exact hz0 (map_zero _)

  have hMnt : ∀ v : S, Nontrivial (fixedVectors (π v) (K' v)) := by
    intro v
    by_contra hv
    rw [not_nontrivial_iff_subsingleton] at hv
    apply hs0
    have : ∀ t : ⨂[ℂ] u : S, fixedVectors (π u) (K' u), t = 0 := by
      intro t
      induction t using PiTensorProduct.induction_on with
      | smul_tprod c w =>
        rw [(PiTensorProduct.tprod ℂ).map_coord_zero v (Subsingleton.elim _ _), smul_zero]
      | add a b ha hb => rw [ha, hb, add_zero]
    exact this s
  have hfd : ∀ v : S, FiniteDimensional ℂ (fixedVectors (π v) (K' v)) :=
    fun v => (hπ v).2 _ (hK'c v) (hK'o v)

  let b : ∀ v : S, Basis (Basis.ofVectorSpaceIndex ℂ (fixedVectors (π v) (K' v))) ℂ
      (fixedVectors (π v) (K' v)) := fun v => Basis.ofVectorSpace ℂ _
  let B := Basis.piTensorProduct b
  obtain ⟨k, hk⟩ : ∃ k, B.repr s k ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hs0 (B.repr.injective (Finsupp.ext fun k => by simp [hcon k]))
  have hadj : ∀ v : S, Algebra.adjoin ℂ (heckeOps (hπs v) (hK'c v) (hK'o v)) = ⊤ := fun v =>
    have : (π v).IsIrreducible := hirr v
    adjoin_eq_top (isSimpleUnder_heckeOps (hπs v) (hK'c v) (hK'o v)
      (Submodule.nontrivial_iff_ne_bot.1 (hMnt v)))
  have hpadj := IsStable.adjoin hp

  have htarget : ∀ w : ∀ v : S, fixedVectors (π v) (K' v), J (tprod ℂ w) ∈ p := by
    intro w
    let r : ∀ v : S, End ℂ (fixedVectors (π v) (K' v)) := fun v => (b v).coord (k v) |>.smulRight (w v)
    have hstep : ∀ T : Finset S, J (PiTensorProduct.map (T.piecewise r fun _ => LinearMap.id) s) ∈ p := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        simp only [Finset.piecewise_empty, PiTensorProduct.map_id, LinearMap.id_apply]
        exact hz
      | insert v T hvT ih =>
        obtain ⟨A, hA, hAt⟩ := lift_adjoin_heckeOps hπs hξ hK'c hK'o hK'e S hSK hSξ v
          (a := r v) (by rw [hadj v]; trivial)
        have hmap : (PiTensorProduct.map ((insert v T).piecewise r fun _ => LinearMap.id)) =
            PiTensorProduct.map (Function.update (fun _ => LinearMap.id) v (r v)) *
              PiTensorProduct.map (T.piecewise r fun _ => LinearMap.id) := by
          rw [← PiTensorProduct.map_mul]
          congr 1
          funext u
          by_cases hu : u = v
          · subst hu
            rw [Finset.piecewise_eq_of_mem _ _ _ (Finset.mem_insert_self _ _),
              Function.update_self, Finset.piecewise_eq_of_notMem _ _ _ hvT]
            rfl
          · rw [Function.update_of_ne hu]
            by_cases huT : u ∈ T
            · rw [Finset.piecewise_eq_of_mem _ _ _ (Finset.mem_insert_of_mem huT),
                Finset.piecewise_eq_of_mem _ _ _ huT]
              rfl
            · rw [Finset.piecewise_eq_of_notMem _ _ _ (by simp [hu, huT]),
                Finset.piecewise_eq_of_notMem _ _ _ huT]
              rfl
        rw [hmap, Module.End.mul_apply, ← hAt]
        exact hpadj A hA _ ih
    have hall := hstep Finset.univ
    rw [Finset.piecewise_univ] at hall
    have hrs : PiTensorProduct.map r s = B.repr s k • tprod ℂ w := by
      have key : PiTensorProduct.map r = (B.coord k).smulRight (tprod ℂ w) := by
        refine B.ext fun k' => ?_
        rw [Basis.piTensorProduct_apply, PiTensorProduct.map_tprod, LinearMap.smulRight_apply,
          Basis.coord_apply, ← Basis.piTensorProduct_apply, Basis.repr_self]
        simp only [r, LinearMap.smulRight_apply, Basis.coord_apply, Basis.repr_self]
        rw [MultilinearMap.map_smul_univ, Finsupp.single_apply]
        by_cases hkk : k' = k
        · subst hkk; simp
        · rw [if_neg hkk]
          obtain ⟨v, hv⟩ : ∃ v, k' v ≠ k v := by
            by_contra hcon
            push Not at hcon
            exact hkk (funext hcon)
          rw [Finset.prod_eq_zero (Finset.mem_univ v) (by simp [Finsupp.single_apply, hv]),
            zero_smul]
      rw [key, LinearMap.smulRight_apply, Basis.coord_apply]
    rw [hrs, map_smul] at hall
    have := p.smul_mem (B.repr s k)⁻¹ hall
    rwa [smul_smul, inv_mul_cancel₀ hk, one_smul] at this
  rw [eq_top_iff]
  rintro t -
  obtain ⟨u, rfl⟩ := hJ t
  have hspan : u ∈ Submodule.span ℂ (range (tprod ℂ : (∀ v : S, fixedVectors (π v) (K' v)) →
      ⨂[ℂ] v : S, fixedVectors (π v) (K' v))) := by
    rw [PiTensorProduct.span_tprod_eq_top]; trivial
  induction hspan using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨w, rfl⟩ := hu
    exact htarget w
  | zero => rw [map_zero]; exact p.zero_mem
  | add a b _ _ ha hb => rw [map_add]; exact p.add_mem ha hb
  | smul c a _ ha => rw [map_smul]; exact p.smul_mem c ha
end GroundTheory.Automorphic.RestrictedTensor
