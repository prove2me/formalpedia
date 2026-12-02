-- Prove2me | solution 1 for UpperTheory.Gal.TranscendenceTraces.famComp_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T10:37:45.854168+00:00
-- url     : https://prove2.me/submissions/ed6ed47b-5367-4f52-a030-13524dcbe1b4

import Mathlib
import Definitions.hex_0c.hex_8b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_IsolateSpec
import Definitions.hex_ae.hex_02.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_PFamComp
import Theorems.hex_2b.hex_9e.Thm_UpperTheory_Gal_TranscendenceTraces_Sq_finite
import Theorems.hex_43.hex_d9.Thm_UpperTheory_Gal_TranscendenceTraces_res_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Gal.TranscendenceTraces
noncomputable section
namespace UpperTheory.Gal.TranscendenceTraces.FamilyComposition
variable {W Z S : Scheme.{0}} (r : W ⟶ Z) (p : Z ⟶ S)
variable {r p}
variable (r p)
private lemma zsmul_finsum_mem {ι M : Type*} [AddCommGroup M] (d : ℤ) {s : Set ι} (f : ι → M) (hs : s.Finite) :
    d • ∑ᶠ i ∈ s, f i = ∑ᶠ i ∈ s, d • f i :=
  (zsmulAddGroupHom d).map_finsum_mem f hs
end UpperTheory.Gal.TranscendenceTraces.FamilyComposition
end
end

set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Gal.TranscendenceTraces
noncomputable section
open UpperTheory.Gal.TranscendenceTraces.FamilyComposition
namespace UpperTheory.Gal.TranscendenceTraces
theorem _root_.solution :
    SumComp → FibFin → FamComp := by
  intro hS hF q i W Z S r p _ _ w' w τ' τ h' h
  refine ⟨⟨fun s => comp0 r p (τ'.deg s) (τ.deg s), fun A s t a => ?_⟩, fun A a => ?_, fun n a => ?_⟩
  · exact ((τ.comm (sqB r p A) s t _).trans
      (congrArg ((τ.deg t).app (sqB r p A)) (τ'.comm (sqC r p A) s t a)))
  · obtain ⟨b1, e1, s1⟩ := h' (sqC r p A) a
    obtain ⟨b2, e2, s2⟩ := h (sqB r p A) b1
    refine ⟨b2, (congrArg ((τ.deg 0).app (sqB r p A)) e1).trans e2, ?_⟩
    intro Ω _ _ x
    haveI fB : IsFinite (pullback.snd p A.u) := Sq.finite (sqB r p A)
    haveI fC : IsFinite (cr r p A) := Sq.finite (sqC r p A)
    have key := hS (cr r p A) (pullback.snd p A.u) Ω x (Sec (tw q i) (gp Ω))
      (fun z => (Wt.mul r w' w) Ω (z ≫ A.v) • Sec.res z a)
    rw [cr_snd] at key
    refine (s2 Ω x).trans (Eq.trans ?_ key.symm)
    refine finsum_mem_congr rfl fun (y : gp Ω ⟶ pullback p A.u) _ => ?_
    have e : (Sec.res y b1 : Sec (tw q i) (gp Ω)) = ∑ᶠ z ∈ fib (cr r p A) y, w' Ω (z ≫ A.v) • Sec.res z a := s1 Ω y
    refine (congrArg (fun m => w Ω (y ≫ pullback.fst p A.u) • m) e).trans ?_
    refine (zsmul_finsum_mem _ _ (hF (cr r p A) Ω y)).trans ?_
    refine finsum_mem_congr rfl fun z hz => ?_
    have hy : (z ≫ A.v) ≫ r = y ≫ pullback.fst p A.u := by
      have hz' : z ≫ cr r p A = y := hz
      rw [← hz', Category.assoc, Category.assoc, cr_fst]
    change _ = (w' Ω (z ≫ A.v) * w Ω ((z ≫ A.v) ≫ r)) • Sec.res z a
    rw [hy, mul_comm, mul_smul]
  · let t1 : (sqB r p (Sq.self (r ≫ p))).To (Sq.self p) :=
      ⟨𝟙 S, pullback.fst p (𝟙 S), Category.comp_id _, Category.comp_id _,
        pullback.condition⟩
    let t2 : (sqC r p (Sq.self (r ≫ p))).To (Sq.self r) :=
      ⟨pullback.fst p (𝟙 S), 𝟙 W, Category.comp_id _, Category.comp_id _, by
        have := cr_fst r p (Sq.self (r ≫ p))
        exact (Eq.trans this.symm rfl : _)⟩
    have n1 := (τ.deg n).nat t1 ((τ'.deg n).app (Sq.self r) a)
    have n2 := (τ'.deg n).nat t2 a
    have e1 : (τ.deg n).app (Sq.self p) ((τ'.deg n).app (Sq.self r) a) =
        (τ.deg n).app (sqB r p (Sq.self (r ≫ p))) (Sec.res (pullback.fst p (𝟙 S)) ((τ'.deg n).app (Sq.self r) a)) :=
      (res_id _).symm.trans n1
    have e2 : Sec.res (pullback.fst p (𝟙 S)) ((τ'.deg n).app (Sq.self r) a) =
        (τ'.deg n).app (sqC r p (Sq.self (r ≫ p))) a :=
      n2.trans (congrArg _ (res_id a))
    exact (e1.trans (congrArg _ e2)).symm
end UpperTheory.Gal.TranscendenceTraces
