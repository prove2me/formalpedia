-- Prove2me | solution 1 for ConstTimeSurgeryHGP.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:32:39.299086+00:00
-- url     : https://prove2.me/submissions/d002ab5e-f8c6-4cb6-99f0-1b1d94d419d9

import Mathlib
import Definitions.hex_b6.hex_85.Def_ConstTimeSurgeryHGP_Gadget

open ConstTimeSurgeryHGP

namespace Prop1Aux

open BasedComplex

variable {A C : BasedComplex}

lemma cone_bd_mulVec (f : ChainMap A C) (b : A.Cell → ZMod 2) (y : C.Cell → ZMod 2) :
    (cone f).bd.mulVec (Sum.elim b y : (cone f).Cell → ZMod 2) =
      (Sum.elim (A.bd.mulVec b) (f.mat.mulVec b + C.bd.mulVec y) : (cone f).Cell → ZMod 2) := by
  show (Matrix.fromBlocks A.bd 0 f.mat C.bd).mulVec (Sum.elim b y) = _
  rw [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec,
    add_zero]

lemma elim_split (f : ChainMap A C) (z : (cone f).Cell → ZMod 2) :
    z = (Sum.elim (fun a => z (Sum.inl a)) (fun q => z (Sum.inr q)) : (cone f).Cell → ZMod 2) := by
  funext p; cases p <;> rfl

lemma inclVec_eq (f : ChainMap A C) (x : C.Cell → ZMod 2) :
    inclVec f x = (Sum.elim 0 x : (cone f).Cell → ZMod 2) := rfl

lemma chain_add {X : BasedComplex} {k : ℤ} {u v : X.Cell → ZMod 2} (hu : X.IsChain k u)
    (hv : X.IsChain k v) : X.IsChain k (u + v) := by
  intro p hp
  by_cases h : u p = 0
  · have : v p ≠ 0 := by simpa [h] using hp
    exact hv p this
  · exact hu p h

lemma chain_smul {X : BasedComplex} {k : ℤ} {u : X.Cell → ZMod 2} (s : ZMod 2)
    (hu : X.IsChain k u) : X.IsChain k (s • u) := by
  intro p hp
  have : u p ≠ 0 := by
    intro h; apply hp; simp [h]
  exact hu p this

lemma chain_map (f : ChainMap A C) {k : ℤ} {b : A.Cell → ZMod 2} (hb : A.IsChain k b) :
    C.IsChain k (f.mat.mulVec b) := by
  intro q hq
  obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
  have h1 : f.mat q a ≠ 0 := left_ne_zero_of_mul ha
  have h2 : b a ≠ 0 := right_ne_zero_of_mul ha
  rw [f.mat_deg q a h1]
  exact hb a h2

lemma comm_mulVec (f : ChainMap A C) (b : A.Cell → ZMod 2) :
    C.bd.mulVec (f.mat.mulVec b) = f.mat.mulVec (A.bd.mulVec b) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, f.comm]

/-- A chain supported in a degree with no cells vanishes. -/
lemma chain_eq_zero {X : BasedComplex} {k : ℤ} (hk : ∀ p, X.deg p ≠ k) (u : X.Cell → ZMod 2)
    (hu : X.IsChain k u) : u = 0 := by
  funext p
  by_contra h
  exact hk p (hu p h)

lemma two_add_self (u : C.Cell → ZMod 2) : u + u = 0 := by
  funext p; exact CharTwo.add_self_eq_zero (u p)

end Prop1Aux

open Prop1Aux in
theorem solution {C G : BasedComplex} (hC : IsTwoTerm C) (c : C.Cell → ZMod 2)
    (hc : C.IsCycle 1 c) (hc0 : c ≠ 0) (g : ChainMap G C) (hG : IsThreeTerm G)
    (h2 : GadgetCond2 G) (h3 : GadgetCond3 g c) :
    (InclHomologySurjective g 1 ∧
        InclHomologyKernel g 1 (fun x => ∃ s : ZMod 2, C.IsBoundary 1 (x + s • c))) ∧
      (InclHomologySurjective g 0 ∧ InclHomologyKernel g 0 (fun x => C.IsBoundary 0 x)) := by
  -- degrees present in `C` and `G`
  have hCdeg : ∀ q, C.deg q = 1 ∨ C.deg q = 0 := by
    intro q; have := hC q
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using this
  have hGdeg : ∀ a, G.deg a = 1 ∨ G.deg a = 0 ∨ G.deg a = -1 := by
    intro a; have := hG a
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using this
  have hC2 : ∀ q, C.deg q ≠ 2 := fun q => by rcases hCdeg q with h | h <;> omega
  have hCm1 : ∀ q, C.deg q ≠ -1 := fun q => by rcases hCdeg q with h | h <;> omega
  -- a degree-0 chain of `C` is a cycle
  have hC0cyc : ∀ x : C.Cell → ZMod 2, C.IsChain 0 x → C.bd.mulVec x = 0 := by
    intro x hx
    funext p
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    refine Finset.sum_eq_zero (fun q _ => ?_)
    by_cases hq : x q = 0
    · rw [hq, mul_zero]
    · by_cases hb : C.bd p q = 0
      · rw [hb, zero_mul]
      · exfalso
        have h1 := C.bd_deg p q hb
        rw [hx q hq] at h1
        exact hCm1 p (by omega)
  -- the all-ones vertex vector has zero boundary and maps to `c`
  have hones_chain : G.IsChain 1 (G.onesAt 1) := by
    intro a ha
    unfold BasedComplex.onesAt at ha
    by_contra h
    exact ha (if_neg h)
  have hones_cyc : G.bd.mulVec (G.onesAt 1) = 0 :=
    (h3.2.1 (G.onesAt 1) hones_chain).mpr (Or.inr rfl)
  have hgones : g.mat.mulVec (G.onesAt 1) = c := h3.2.2
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · -- surjectivity in degree 1
    intro z hz
    set a : G.Cell → ZMod 2 := fun p => z (Sum.inl p) with hadef
    set x' : C.Cell → ZMod 2 := fun q => z (Sum.inr q) with hx'def
    have hzs := elim_split g z
    have hcyc := hz.2
    rw [hzs, cone_bd_mulVec] at hcyc
    have hA : G.bd.mulVec a = 0 := by
      funext p; exact congrFun hcyc (Sum.inl p)
    have hB : g.mat.mulVec a + C.bd.mulVec x' = 0 := by
      funext q; exact congrFun hcyc (Sum.inr q)
    have ha_chain : G.IsChain 0 a := by
      intro p hp
      have := hz.1 (Sum.inl p) hp
      change G.deg p + 1 = 1 at this
      omega
    have hx'_chain : C.IsChain 1 x' := fun q hq => hz.1 (Sum.inr q) hq
    obtain ⟨b, hb, hab⟩ := h2.1 a ⟨ha_chain, hA⟩
    refine ⟨x' + g.mat.mulVec b, ⟨chain_add hx'_chain (chain_map g hb), ?_⟩, ?_⟩
    · rw [Matrix.mulVec_add, comm_mulVec, ← hab, add_comm]
      exact hB
    · refine ⟨Sum.elim b 0, ?_, ?_⟩
      · intro p hp
        cases p with
        | inl p => change G.deg p + 1 = 1 + 1; have := hb p hp; omega
        | inr q => exact absurd rfl hp
      · rw [cone_bd_mulVec, Matrix.mulVec_zero, add_zero, inclVec_eq, hzs, ← hab]
        funext p
        cases p with
        | inl p =>
          show z (Sum.inl p) + 0 = a p
          rw [add_zero]
        | inr q =>
          show z (Sum.inr q) + (x' q + (g.mat.mulVec b) q) = (g.mat.mulVec b) q
          rw [← add_assoc]
          show x' q + x' q + (g.mat.mulVec b) q = (g.mat.mulVec b) q
          rw [CharTwo.add_self_eq_zero, zero_add]
  · -- kernel in degree 1
    intro x hx
    constructor
    · rintro ⟨w, hw, hwx⟩
      have hws := elim_split g w
      set b : G.Cell → ZMod 2 := fun p => w (Sum.inl p) with hbdef
      set y : C.Cell → ZMod 2 := fun q => w (Sum.inr q) with hydef
      have hb_chain : G.IsChain 1 b := by
        intro p hp
        have := hw (Sum.inl p) hp
        change G.deg p + 1 = 1 + 1 at this
        omega
      have hy0 : y = 0 := chain_eq_zero (k := 1 + 1) (fun q => by have := hCdeg q; omega) y
        (fun q hq => hw (Sum.inr q) hq)
      rw [hws, cone_bd_mulVec, inclVec_eq, hy0, Matrix.mulVec_zero, add_zero] at hwx
      have hbcyc : G.bd.mulVec b = 0 := by
        funext p; exact (congrFun hwx (Sum.inl p)).symm
      have hxb : x = g.mat.mulVec b := by
        funext q; exact congrFun hwx (Sum.inr q)
      rcases (h3.2.1 b hb_chain).mp hbcyc with hb0 | hb1
      · refine ⟨0, 0, fun _ h => (h rfl).elim, ?_⟩
        rw [hxb, hb0, Matrix.mulVec_zero, Matrix.mulVec_zero, zero_smul, add_zero]
      · refine ⟨1, 0, fun _ h => (h rfl).elim, ?_⟩
        rw [hxb, hb1, hgones, one_smul, Matrix.mulVec_zero, two_add_self]
    · rintro ⟨s, y, hy, hxy⟩
      have hy0 : y = 0 := chain_eq_zero (k := 1 + 1) (fun q => by have := hCdeg q; omega) y hy
      rw [hy0, Matrix.mulVec_zero] at hxy
      have hxs : x = s • c := by
        have : x + s • c + s • c = s • c := by rw [hxy, zero_add]
        rwa [add_assoc, two_add_self, add_zero] at this
      refine ⟨Sum.elim (s • G.onesAt 1) 0, ?_, ?_⟩
      · intro p hp
        cases p with
        | inl p =>
          change G.deg p + 1 = 1 + 1
          have := chain_smul s hones_chain p hp
          omega
        | inr q => exact absurd rfl hp
      · rw [cone_bd_mulVec, Matrix.mulVec_zero, add_zero, inclVec_eq, Matrix.mulVec_smul,
          Matrix.mulVec_smul, hones_cyc, hgones, smul_zero, hxs]
  · -- surjectivity in degree 0
    intro z hz
    set a : G.Cell → ZMod 2 := fun p => z (Sum.inl p) with hadef
    set x' : C.Cell → ZMod 2 := fun q => z (Sum.inr q) with hx'def
    have hzs := elim_split g z
    have hcyc := hz.2
    rw [hzs, cone_bd_mulVec] at hcyc
    have hA : G.bd.mulVec a = 0 := by
      funext p; exact congrFun hcyc (Sum.inl p)
    have ha_chain : G.IsChain (-1) a := by
      intro p hp
      have := hz.1 (Sum.inl p) hp
      change G.deg p + 1 = 0 at this
      omega
    have hx'_chain : C.IsChain 0 x' := fun q hq => hz.1 (Sum.inr q) hq
    obtain ⟨b, hb, hab⟩ := h2.2 a ⟨ha_chain, hA⟩
    have hb0 : G.IsChain 0 b := fun p hp => by have := hb p hp; omega
    have hgb : C.IsChain 0 (g.mat.mulVec b) := chain_map g hb0
    refine ⟨x' + g.mat.mulVec b, ⟨chain_add hx'_chain hgb, hC0cyc _ (chain_add hx'_chain hgb)⟩, ?_⟩
    refine ⟨Sum.elim b 0, ?_, ?_⟩
    · intro p hp
      cases p with
      | inl p =>
        change G.deg p + 1 = 0 + 1
        have := hb p hp
        omega
      | inr q => exact absurd rfl hp
    · rw [cone_bd_mulVec, Matrix.mulVec_zero, add_zero, inclVec_eq, hzs, ← hab]
      funext p
      cases p with
      | inl p =>
        show z (Sum.inl p) + 0 = a p
        rw [add_zero]
      | inr q =>
        show z (Sum.inr q) + (x' q + (g.mat.mulVec b) q) = (g.mat.mulVec b) q
        rw [← add_assoc]
        show x' q + x' q + (g.mat.mulVec b) q = (g.mat.mulVec b) q
        rw [CharTwo.add_self_eq_zero, zero_add]
  · -- kernel in degree 0
    intro x hx
    constructor
    · rintro ⟨w, hw, hwx⟩
      have hws := elim_split g w
      set b : G.Cell → ZMod 2 := fun p => w (Sum.inl p) with hbdef
      set y : C.Cell → ZMod 2 := fun q => w (Sum.inr q) with hydef
      have hb_chain : G.IsChain 0 b := by
        intro p hp
        have := hw (Sum.inl p) hp
        change G.deg p + 1 = 0 + 1 at this
        omega
      have hy_chain : C.IsChain 1 y := by
        intro q hq
        have := hw (Sum.inr q) hq
        change C.deg q = 0 + 1 at this
        omega
      rw [hws, cone_bd_mulVec, inclVec_eq] at hwx
      have hbcyc : G.bd.mulVec b = 0 := by
        funext p; exact (congrFun hwx (Sum.inl p)).symm
      have hxb : x = g.mat.mulVec b + C.bd.mulVec y := by
        funext q; exact congrFun hwx (Sum.inr q)
      obtain ⟨b', hb', hbb'⟩ := h2.1 b ⟨hb_chain, hbcyc⟩
      have hb'1 : G.IsChain 1 b' := fun p hp => by have := hb' p hp; omega
      refine ⟨g.mat.mulVec b' + y, ?_, ?_⟩
      · intro q hq
        have := chain_add (chain_map g hb'1) hy_chain q hq
        omega
      · rw [Matrix.mulVec_add, comm_mulVec, ← hbb', hxb]
    · rintro ⟨y, hy, hxy⟩
      refine ⟨Sum.elim 0 y, ?_, ?_⟩
      · intro p hp
        cases p with
        | inl p => exact absurd rfl hp
        | inr q => exact hy q hp
      · rw [cone_bd_mulVec, inclVec_eq, Matrix.mulVec_zero, Matrix.mulVec_zero, zero_add, hxy]
