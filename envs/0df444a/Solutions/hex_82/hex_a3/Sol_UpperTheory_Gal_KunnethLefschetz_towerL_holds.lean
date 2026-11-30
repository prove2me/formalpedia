-- Prove2me | solution 1 for UpperTheory.Gal.KunnethLefschetz.towerL_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T01:30:32.797176+00:00
-- url     : https://prove2.me/submissions/c53c4b0e-aee0-4916-8264-1d2c0cee65d5

import Definitions.hex_ff.hex_7d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_BasisOne
import Definitions.hex_4d.hex_7c.Def_Development_EtaleCohomology_EtaleTrace_LRingPf
import Definitions.hex_34.hex_77.Def_Development_EtaleCohomology_EtaleTrace_LPdCut
import Definitions.hex_63.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCupUnitAndPrimitiveRootClassesStatement
import Definitions.hex_94.hex_ac.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ProjTrans
import Definitions.hex_81.hex_7d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_PTowerL
import Theorems.hex_15.hex_97.Thm_GlobalTheory_EtC_ClsSpec_exists_root
import Theorems.hex_c1.hex_cf.Thm_GlobalTheory_T_tateTwistCup_unit_and_primitiveRoot_classes
import Theorems.hex_67.hex_04.Thm_LateralTheory_EtaleTrace_LPdCut_unit_of
import Theorems.hex_10.hex_72.Thm_LateralTheory_EtaleTrace_LRingPf_cast_cast
import Theorems.hex_c7.hex_2d.Thm_UpperTheory_Reformulated_B_Qi50_seq_sec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.EtaleTrace LateralTheory.EtaleTrace.LRingPf
namespace UpperTheory.Gal.KunnethLefschetz
private theorem seq_sec (P : ℕ → Type 1) (hf : ∀ j, Finite (P j)) (hn : ∀ j, Nonempty (P j))
    (t : ∀ j, P (j + 1) → P j) : ∃ s : ∀ j, P j, ∀ j, t j (s (j + 1)) = s j :=
  _root_.UpperTheory.Reformulated.B.Qi50.seq_sec P hf hn t
private theorem cast_root {q : ℕ} {X : Scheme.{0}} (ζ : Prim q Γ(X, ⊤)) (a : ℤ) (ha : a = 0) (h0 : (0 : ℤ) = 0) :
    Ht.cast h0 ha (rootClass a ζ) = rootClass 0 ζ := by
  subst ha; rfl
end UpperTheory.Gal.KunnethLefschetz
end
end

set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.EtaleTrace LateralTheory.EtaleTrace.LRingPf
open UpperTheory UpperTheory.Gal UpperTheory.Gal.KunnethLefschetz
namespace UpperTheory.Gal.KunnethLefschetz
theorem _root_.solution : TowerL := by
  unfold TowerL Tower
  intro hI l _ k _ _ hl i
  have hp : ∀ j : ℕ, IsUnit (((l ^ j : ℕ)) : k) := fun j => by
    push_cast
    exact (IsUnit.mk0 _ hl).pow j
  have hinv : ∀ j : ℕ, Inv (l ^ j) (sch.obj (S k)) := fun j U hU => by
    obtain ⟨x⟩ := hU
    exact LPdCut.unit_of x (hp j)
  let P : ℕ → Type 1 := fun j => {w : Ht (l ^ j) (sch.obj (S k)) 0 i × Ht (l ^ j) (sch.obj (S k)) 0 (-i) //
    (cup (l ^ j) w.1 w.2).cast (add_zero 0) (add_neg_cancel i) = one (l ^ j) (sch.obj (S k))}
  have hf : ∀ j, Finite (P j) := fun j => by
    have := hI.e4 (l ^ j) k (hp j) (𝟙 (S k)) 0 i
    have := hI.e4 (l ^ j) k (hp j) (𝟙 (S k)) 0 (-i)
    infer_instance
  have hn : ∀ j, Nonempty (P j) := fun j => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic (l ^ j) k) (by
      rw [Polynomial.degree_cyclotomic]
      exact_mod_cast (Nat.totient_pos.2 (NeZero.pos (l ^ j))).ne')
    let z0 : Prim (l ^ j) k := ⟨z, hp j, by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_cyclotomic]
      exact hz⟩
    let ζ : Prim (l ^ j) Γ(S k, ⊤) := z0.map (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
    obtain ⟨h1, h2⟩ := (GlobalTheory.T.tateTwistCup_unit_and_primitiveRoot_classes (l ^ j)).2 (S k) ζ i (-i)
    refine ⟨⟨(rootClass i ζ, rootClass (-i) ζ), ?_⟩⟩
    change Ht.cast _ _ (cup (l ^ j) (rootClass i ζ) (rootClass (-i) ζ)) = _
    rw [h1, LRingPf.cast_cast]
    exact (cast_root ζ _ _ _).trans h2
  let t : ∀ j, P (j + 1) → P j := fun j w =>
    ⟨(red (l ^ (j + 1)) (l ^ j) _ 0 i w.1.1, red (l ^ (j + 1)) (l ^ j) _ 0 (-i) w.1.2), by
      have hA := hI.a11 (l ^ (j + 1)) (l ^ j) (pow_dvd_pow l (Nat.le_succ j)) (sch.obj (S k))
      have h := congrArg (red (l ^ (j + 1)) (l ^ j) (sch.obj (S k)) 0 0) w.2
      rw [red_cast, hA.1, (hA.2.1 (hinv (j + 1))).1] at h
      exact h⟩
  obtain ⟨s, hs⟩ := seq_sec P hf hn t
  exact ⟨⟨fun j => (s j).1.1, fun j => congrArg (fun w : P j => w.1.1) (hs j)⟩,
    ⟨fun j => (s j).1.2, fun j => congrArg (fun w : P j => w.1.2) (hs j)⟩, fun j => (s j).2⟩
end UpperTheory.Gal.KunnethLefschetz
