-- Prove2me | solution 1 for AdvFaultPCP.lemma_2_24
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:27:31.756622+00:00
-- url     : https://prove2.me/submissions/25ea9e8a-a2af-4c89-9b14-5ee2a9c765e0

import Definitions.hex_7c.hex_cc.Def_AdvFaultPCP_Codes
import Definitions.hex_d6.hex_37.Def_AdvFaultPCP_Circuits
import Definitions.hex_7a.hex_2a.Def_AdvFaultPCP_Gadgets

set_option autoImplicit false

open AdvFaultPCP

open Classical

namespace L224

variable {F N1 N2 : Type*} [Field F]

/-- The pre-fault state of the composite run at timestep `t + 1`. -/
noncomputable def pre (R1 : Circuit F N1) (R2 : Circuit F N2) (Fa : Fault F (N1 ⊕ N2))
    (Y : N1 ⊕ N2 → F) (t : ℕ) : N1 ⊕ N2 → F :=
  Circuit.mask ((Circuit.parComp R1 R2).act (t + 1))
    ((Circuit.parComp R1 R2).layer t ((Circuit.parComp R1 R2).runF Fa Y t))

/-- The additive fault on the left block reproducing the composite run. -/
noncomputable def faultL (R1 : Circuit F N1) (R2 : Circuit F N2) (Fa : Fault F (N1 ⊕ N2))
    (Y : N1 ⊕ N2 → F) : Fault F N1 :=
  fun t s j => s j + (Fa t (pre R1 R2 Fa Y t) (Sum.inl j) - pre R1 R2 Fa Y t (Sum.inl j))

/-- The additive fault on the right block reproducing the composite run. -/
noncomputable def faultR (R1 : Circuit F N1) (R2 : Circuit F N2) (Fa : Fault F (N1 ⊕ N2))
    (Y : N1 ⊕ N2 → F) : Fault F N2 :=
  fun t s j => s j + (Fa t (pre R1 R2 Fa Y t) (Sum.inr j) - pre R1 R2 Fa Y t (Sum.inr j))

lemma par_act_inl (R1 : Circuit F N1) (R2 : Circuit F N2) (t : ℕ) (j : N1) :
    Sum.inl j ∈ (Circuit.parComp R1 R2).act t ↔ j ∈ R1.act t := by
  simp [Circuit.parComp]

lemma par_act_inr (R1 : Circuit F N1) (R2 : Circuit F N2) (t : ℕ) (j : N2) :
    Sum.inr j ∈ (Circuit.parComp R1 R2).act t ↔ j ∈ R2.act t := by
  simp [Circuit.parComp]

lemma runF_succ {N : Type*} (R : Circuit F N) (Fa : Fault F N) (Y : N → F) (t : ℕ) :
    R.runF Fa Y (t + 1) = Circuit.mask (R.act (t + 1))
      (Fa t (Circuit.mask (R.act (t + 1)) (R.layer t (R.runF Fa Y t)))) := rfl

lemma par_runF (R1 : Circuit F N1) (R2 : Circuit F N2) (Fa : Fault F (N1 ⊕ N2))
    (Y : N1 ⊕ N2 → F) : ∀ t,
    (fun j => (Circuit.parComp R1 R2).runF Fa Y t (Sum.inl j)) =
        R1.runF (faultL R1 R2 Fa Y) (fun j => Y (Sum.inl j)) t ∧
      (fun j => (Circuit.parComp R1 R2).runF Fa Y t (Sum.inr j)) =
        R2.runF (faultR R1 R2 Fa Y) (fun j => Y (Sum.inr j)) t := by
  intro t
  induction t with
  | zero =>
    constructor
    · funext j
      simp only [Circuit.runF, Circuit.mask, par_act_inl]
    · funext j
      simp only [Circuit.runF, Circuit.mask, par_act_inr]
  | succ t ih =>
    obtain ⟨ihl, ihr⟩ := ih
    constructor
    · funext j
      rw [runF_succ, runF_succ]
      change Circuit.mask _ (Fa t (pre R1 R2 Fa Y t)) (Sum.inl j) = _
      by_cases hj : j ∈ R1.act (t + 1)
      · have hpre : pre R1 R2 Fa Y t (Sum.inl j) =
            R1.layer t (R1.runF (faultL R1 R2 Fa Y) (fun j => Y (Sum.inl j)) t) j := by
          rw [← ihl]
          simp only [pre, Circuit.mask, par_act_inl, if_pos hj]
          rfl
        simp only [Circuit.mask, par_act_inl, if_pos hj, faultL, hpre]
        ring
      · simp only [Circuit.mask, par_act_inl, if_neg hj]
    · funext j
      rw [runF_succ, runF_succ]
      change Circuit.mask _ (Fa t (pre R1 R2 Fa Y t)) (Sum.inr j) = _
      by_cases hj : j ∈ R2.act (t + 1)
      · have hpre : pre R1 R2 Fa Y t (Sum.inr j) =
            R2.layer t (R2.runF (faultR R1 R2 Fa Y) (fun j => Y (Sum.inr j)) t) j := by
          rw [← ihr]
          simp only [pre, Circuit.mask, par_act_inr, if_pos hj]
          rfl
        simp only [Circuit.mask, par_act_inr, if_pos hj, faultR, hpre]
        ring
      · simp only [Circuit.mask, par_act_inr, if_neg hj]

lemma pre_zero_out (R1 : Circuit F N1) (R2 : Circuit F N2) (Fa : Fault F (N1 ⊕ N2))
    (Y : N1 ⊕ N2 → F) (t : ℕ) (j : N1 ⊕ N2) (hj : j ∉ (Circuit.parComp R1 R2).act (t + 1)) :
    pre R1 R2 Fa Y t j = 0 := by
  simp [pre, Circuit.mask, hj]

lemma faultSuppL (R1 : Circuit F N1) (R2 : Circuit F N2) (Fa : Fault F (N1 ⊕ N2))
    (Y : N1 ⊕ N2 → F) (p : N1 × ℕ) (hp : p ∈ R1.faultSupp (faultL R1 R2 Fa Y)) :
    (Sum.inl p.1, p.2) ∈ (Circuit.parComp R1 R2).faultSupp Fa := by
  obtain ⟨j, t⟩ := p
  obtain ⟨h1, h2, h3, s, _, hne⟩ := hp
  simp only at h1 h2 h3 hne ⊢
  have ht : t - 1 + 1 = t := by omega
  refine ⟨h1, h2, (par_act_inl R1 R2 t j).mpr h3, pre R1 R2 Fa Y (t - 1), ?_, ?_⟩
  · intro i hi
    apply pre_zero_out
    rw [ht]; exact hi
  · intro h
    apply hne
    simp only [faultL]
    rw [h]
    ring

lemma faultSuppR (R1 : Circuit F N1) (R2 : Circuit F N2) (hT : R1.T = R2.T)
    (Fa : Fault F (N1 ⊕ N2))
    (Y : N1 ⊕ N2 → F) (p : N2 × ℕ) (hp : p ∈ R2.faultSupp (faultR R1 R2 Fa Y)) :
    (Sum.inr p.1, p.2) ∈ (Circuit.parComp R1 R2).faultSupp Fa := by
  obtain ⟨j, t⟩ := p
  obtain ⟨h1, h2, h3, s, _, hne⟩ := hp
  simp only at h1 h2 h3 hne ⊢
  have ht : t - 1 + 1 = t := by omega
  refine ⟨h1, ?_, (par_act_inr R1 R2 t j).mpr h3, pre R1 R2 Fa Y (t - 1), ?_, ?_⟩
  · show t ≤ R1.T
    omega
  · intro i hi
    apply pre_zero_out
    rw [ht]; exact hi
  · intro h
    apply hne
    simp only [faultR]
    rw [h]
    ring

lemma tranSuppL_iff (R1 : Circuit F N1) (R2 : Circuit F N2) (Fa : Fault F (N1 ⊕ N2))
    (Y : N1 ⊕ N2 → F) (p : N1 × ℕ) :
    (Sum.inl p.1, p.2) ∈ (Circuit.parComp R1 R2).tranSupp Fa Y ↔
      p ∈ R1.tranSupp (faultL R1 R2 Fa Y) (fun j => Y (Sum.inl j)) := by
  obtain ⟨j, t⟩ := p
  have h : (Circuit.parComp R1 R2).runF Fa Y t (Sum.inl j) =
      R1.runF (faultL R1 R2 Fa Y) (fun j => Y (Sum.inl j)) t j :=
    congrFun (par_runF R1 R2 Fa Y t).1 j
  simp only [Circuit.tranSupp, Set.mem_setOf_eq, par_act_inl, ← h]
  rfl

lemma tranSuppR_iff (R1 : Circuit F N1) (R2 : Circuit F N2) (hT : R1.T = R2.T)
    (Fa : Fault F (N1 ⊕ N2)) (Y : N1 ⊕ N2 → F) (p : N2 × ℕ) :
    (Sum.inr p.1, p.2) ∈ (Circuit.parComp R1 R2).tranSupp Fa Y ↔
      p ∈ R2.tranSupp (faultR R1 R2 Fa Y) (fun j => Y (Sum.inr j)) := by
  obtain ⟨j, t⟩ := p
  have h : (Circuit.parComp R1 R2).runF Fa Y t (Sum.inr j) =
      R2.runF (faultR R1 R2 Fa Y) (fun j => Y (Sum.inr j)) t j :=
    congrFun (par_runF R1 R2 Fa Y t).2 j
  simp only [Circuit.tranSupp, Set.mem_setOf_eq, par_act_inr, ← h]
  show (t ≤ R1.T ∧ _) ↔ (t ≤ R2.T ∧ _)
  rw [hT]

lemma push_val {ι N : Type*} (e : ι → N) (he : Function.Injective e) (y : ι → F) (i : ι) :
    Circuit.push e y (e i) = y i := by
  unfold Circuit.push
  have h : ∃ i', e i' = e i := ⟨i, rfl⟩
  rw [dif_pos h]
  exact congrArg y (he h.choose_spec)

lemma push_none {ι N : Type*} (e : ι → N) (y : ι → F) (j : N) (hj : ¬ ∃ i, e i = j) :
    Circuit.push e y j = 0 := by
  unfold Circuit.push
  rw [dif_neg hj]

lemma push_inl {ι1 ι2 : Type*} (e1 : ι1 → N1) (e2 : ι2 → N2) (he1 : Function.Injective e1)
    (he2 : Function.Injective e2) (y : ι1 ⊕ ι2 → F) :
    (fun j => Circuit.push (Sum.map e1 e2) y (Sum.inl j)) =
      Circuit.push e1 (fun i => y (Sum.inl i)) := by
  have hinj : Function.Injective (Sum.map e1 e2) := he1.sumMap he2
  funext j
  by_cases h : ∃ i, e1 i = j
  · obtain ⟨i, rfl⟩ := h
    rw [push_val e1 he1]
    exact push_val (Sum.map e1 e2) hinj y (Sum.inl i)
  · rw [push_none e1 _ j h]
    apply push_none
    rintro ⟨i, hi⟩
    cases i with
    | inl i => exact h ⟨i, Sum.inl_injective hi⟩
    | inr i => simp at hi

lemma push_inr {ι1 ι2 : Type*} (e1 : ι1 → N1) (e2 : ι2 → N2) (he1 : Function.Injective e1)
    (he2 : Function.Injective e2) (y : ι1 ⊕ ι2 → F) :
    (fun j => Circuit.push (Sum.map e1 e2) y (Sum.inr j)) =
      Circuit.push e2 (fun i => y (Sum.inr i)) := by
  have hinj : Function.Injective (Sum.map e1 e2) := he1.sumMap he2
  funext j
  by_cases h : ∃ i, e2 i = j
  · obtain ⟨i, rfl⟩ := h
    rw [push_val e2 he2]
    exact push_val (Sum.map e1 e2) hinj y (Sum.inr i)
  · rw [push_none e2 _ j h]
    apply push_none
    rintro ⟨i, hi⟩
    cases i with
    | inl i => simp at hi
    | inr i => exact h ⟨i, Sum.inr_injective hi⟩

lemma range_sumMap {ι1 ι2 : Type*} (e1 : ι1 → N1) (e2 : ι2 → N2) (A1 : Finset N1)
    (A2 : Finset N2) (h1 : Set.range e1 = ↑A1) (h2 : Set.range e2 = ↑A2) :
    Set.range (Sum.map e1 e2) = ↑(A1.disjSum A2) := by
  ext j
  cases j with
  | inl j =>
    simp only [Set.mem_range, Finset.mem_coe, Finset.inl_mem_disjSum]
    constructor
    · rintro ⟨i, hi⟩
      cases i with
      | inl i =>
        simp only [Sum.map_inl, Sum.inl.injEq] at hi
        subst hi
        have : e1 i ∈ Set.range e1 := ⟨i, rfl⟩
        rw [h1] at this
        simpa using this
      | inr i => simp at hi
    · intro hj
      have hj' : j ∈ (↑A1 : Set N1) := by simpa using hj
      rw [← h1] at hj'
      obtain ⟨i, rfl⟩ := hj'
      exact ⟨Sum.inl i, rfl⟩
  | inr j =>
    simp only [Set.mem_range, Finset.mem_coe, Finset.inr_mem_disjSum]
    constructor
    · rintro ⟨i, hi⟩
      cases i with
      | inl i => simp at hi
      | inr i =>
        simp only [Sum.map_inr, Sum.inr.injEq] at hi
        subst hi
        have : e2 i ∈ Set.range e2 := ⟨i, rfl⟩
        rw [h2] at this
        simpa using this
    · intro hj
      have hj' : j ∈ (↑A2 : Set N2) := by simpa using hj
      rw [← h2] at hj'
      obtain ⟨i, rfl⟩ := hj'
      exact ⟨Sum.inr i, rfl⟩

lemma faultL_noFault (R1 : Circuit F N1) (R2 : Circuit F N2) (Y : N1 ⊕ N2 → F) :
    faultL R1 R2 Circuit.noFault Y = Circuit.noFault := by
  funext t s j
  simp [faultL, Circuit.noFault]

lemma faultR_noFault (R1 : Circuit F N1) (R2 : Circuit F N2) (Y : N1 ⊕ N2 → F) :
    faultR R1 R2 Circuit.noFault Y = Circuit.noFault := by
  funext t s j
  simp [faultR, Circuit.noFault]

end L224

open L224 in
theorem solution {F N1 N2 ι1 ι2 κ1 κ2 A1 A2 B1 B2 : Type*} [Field F] [Fintype F]
    [Fintype N1] [Fintype N2]
    (R1 : Circuit F N1) (R2 : Circuit F N2) (hT : R1.T = R2.T)
    (ein1 : ι1 → N1) (eout1 : κ1 → N1) (ein2 : ι2 → N2) (eout2 : κ2 → N2)
    (E1run E1det : Set (Finset (N1 × ℕ))) (E2run E2det : Set (Finset (N2 × ℕ)))
    (D1in : DCode F ι1 A1) (D1out : DCode F κ1 B1) (D2in : DCode F ι2 A2) (D2out : DCode F κ2 B2)
    (O1 : Set (A1 → B1)) (O2 : Set (A2 → B2))
    (h1 : IsFDGadget R1 ein1 eout1 E1run D1in D1out E1det O1)
    (h2 : IsFDGadget R2 ein2 eout2 E2run D2in D2out E2det O2) :
    IsFDGadget (Circuit.parComp R1 R2) (Sum.map ein1 ein2) (Sum.map eout1 eout2)
        (inlFam E1run ∪ inrFam E2run) (D1in.sum D2in) (D1out.sum D2out)
        (inlFam E1det ∪ inrFam E2det)
        {o | ∃ o1 ∈ O1, ∃ o2 ∈ O2, o = fun x : A1 × A2 => (o1 x.1, o2 x.2)} ∧
      (IsMending R1 ein1 eout1 E1run D1out E1det O1 →
        IsMending R2 ein2 eout2 E2run D2out E2det O2 →
        IsMending (Circuit.parComp R1 R2) (Sum.map ein1 ein2) (Sum.map eout1 eout2)
          (inlFam E1run ∪ inrFam E2run) (D1out.sum D2out) (inlFam E1det ∪ inrFam E2det)
          {o | ∃ o1 ∈ O1, ∃ o2 ∈ O2, o = fun x : A1 × A2 => (o1 x.1, o2 x.2)}) := by
  obtain ⟨hio1, hcor1, hdet1⟩ := h1
  obtain ⟨hio2, hcor2, hdet2⟩ := h2
  obtain ⟨hi1, hri1, ho1, hro1⟩ := hio1
  obtain ⟨hi2, hri2, ho2, hro2⟩ := hio2
  have hinL := push_inl (F := F) ein1 ein2 hi1 hi2
  have hinR := push_inr (F := F) ein1 ein2 hi1 hi2
  -- the output of the composite is the pair of outputs
  have hout : ∀ (Fa : Fault F (N1 ⊕ N2)) (y : ι1 ⊕ ι2 → F),
      (Circuit.parComp R1 R2).outF Fa (Sum.map ein1 ein2) (Sum.map eout1 eout2) y =
        Sum.elim
          (R1.outF (faultL R1 R2 Fa (Circuit.push (Sum.map ein1 ein2) y)) ein1 eout1
            (fun i => y (Sum.inl i)))
          (R2.outF (faultR R1 R2 Fa (Circuit.push (Sum.map ein1 ein2) y)) ein2 eout2
            (fun i => y (Sum.inr i))) := by
    intro Fa y
    funext k
    cases k with
    | inl k =>
      have h := congrFun (par_runF R1 R2 Fa (Circuit.push (Sum.map ein1 ein2) y) R1.T).1
        (eout1 k)
      simp only [Circuit.outF, Sum.map_inl, Sum.elim_inl]
      rw [show (Circuit.parComp R1 R2).T = R1.T from rfl, h, hinL]
    | inr k =>
      have h := congrFun (par_runF R1 R2 Fa (Circuit.push (Sum.map ein1 ein2) y) R1.T).2
        (eout2 k)
      simp only [Circuit.outF, Sum.map_inr, Sum.elim_inr]
      rw [show (Circuit.parComp R1 R2).T = R1.T from rfl, h, hinR, hT]
  -- a deviation of a pair codeword splits into deviations of the two codewords
  have hdevsplit : ∀ (x : A1 × A2) (y : ι1 ⊕ ι2 → F),
      IsDev (D1in.sum D2in).bad {(D1in.sum D2in).enc x} y →
        IsDev D1in.bad {D1in.enc x.1} (fun i => y (Sum.inl i)) ∧
          IsDev D2in.bad {D2in.enc x.2} (fun i => y (Sum.inr i)) := by
    rintro x y ⟨c, hc, hav⟩
    rw [Set.mem_singleton_iff] at hc
    subst hc
    refine ⟨⟨_, rfl, ?_⟩, ⟨_, rfl, ?_⟩⟩
    · intro E hE hsub
      apply hav (E.map Function.Embedding.inl) (Or.inl ⟨E, hE, rfl⟩)
      intro q hq
      simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hq
      obtain ⟨i, hi, rfl⟩ := hq
      have := hsub hi
      simpa [supp, DCode.sum] using this
    · intro E hE hsub
      apply hav (E.map Function.Embedding.inr) (Or.inr ⟨E, hE, rfl⟩)
      intro q hq
      simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hq
      obtain ⟨i, hi, rfl⟩ := hq
      have := hsub hi
      simpa [supp, DCode.sum] using this
  -- deviations of the two output codewords combine
  have hdevcomb : ∀ (z1 : κ1 → F) (z2 : κ2 → F) (c1 : κ1 → F) (c2 : κ2 → F),
      Avoids D1out.bad (supp (z1 - c1)) → Avoids D2out.bad (supp (z2 - c2)) →
        Avoids (D1out.sum D2out).bad (supp (Sum.elim z1 z2 - Sum.elim c1 c2)) := by
    intro z1 z2 c1 c2 hz1 hz2 E hE hsub
    rcases hE with ⟨E1, hE1, rfl⟩ | ⟨E2, hE2, rfl⟩
    · apply hz1 E1 hE1
      intro i hi
      have := hsub (Finset.mem_coe.mpr (Finset.mem_map_of_mem Function.Embedding.inl hi))
      simpa [supp] using this
    · apply hz2 E2 hE2
      intro i hi
      have := hsub (Finset.mem_coe.mpr (Finset.mem_map_of_mem Function.Embedding.inr hi))
      simpa [supp] using this
  -- avoiding the composite family splits into the two block families
  have havsplit : ∀ (Fa : Fault F (N1 ⊕ N2)) (Y : N1 ⊕ N2 → F),
      Avoids (inlFam E1run ∪ inrFam E2run) ((Circuit.parComp R1 R2).faultSupp Fa) →
        Avoids E1run (R1.faultSupp (faultL R1 R2 Fa Y)) ∧
          Avoids E2run (R2.faultSupp (faultR R1 R2 Fa Y)) := by
    intro Fa Y hav
    refine ⟨?_, ?_⟩
    · intro E hE hsub
      apply hav (E.image (fun p => (Sum.inl p.1, p.2))) (Or.inl ⟨E, hE, rfl⟩)
      intro q hq
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hq
      obtain ⟨p, hp, rfl⟩ := hq
      exact faultSuppL R1 R2 Fa Y p (hsub hp)
    · intro E hE hsub
      apply hav (E.image (fun p => (Sum.inr p.1, p.2))) (Or.inr ⟨E, hE, rfl⟩)
      intro q hq
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hq
      obtain ⟨p, hp, rfl⟩ := hq
      exact faultSuppR R1 R2 hT Fa Y p (hsub hp)
  -- detections on a block are detections of the composite
  have htrL : ∀ (Fa : Fault F (N1 ⊕ N2)) (y : ι1 ⊕ ι2 → F) (E : Finset (N1 × ℕ)),
      (↑E : Set (N1 × ℕ)) ⊆ R1.tranSupp (faultL R1 R2 Fa (Circuit.push (Sum.map ein1 ein2) y))
        (Circuit.push ein1 (fun i => y (Sum.inl i))) →
      ((E.image (fun p : N1 × ℕ => ((Sum.inl p.1 : N1 ⊕ N2), p.2)) : Finset ((N1 ⊕ N2) × ℕ)) :
        Set ((N1 ⊕ N2) × ℕ)) ⊆
        (Circuit.parComp R1 R2).tranSupp Fa (Circuit.push (Sum.map ein1 ein2) y) := by
    intro Fa y E hE q hq
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    rw [tranSuppL_iff, hinL]
    exact hE hp
  have htrR : ∀ (Fa : Fault F (N1 ⊕ N2)) (y : ι1 ⊕ ι2 → F) (E : Finset (N2 × ℕ)),
      (↑E : Set (N2 × ℕ)) ⊆ R2.tranSupp (faultR R1 R2 Fa (Circuit.push (Sum.map ein1 ein2) y))
        (Circuit.push ein2 (fun i => y (Sum.inr i))) →
      ((E.image (fun p : N2 × ℕ => ((Sum.inr p.1 : N1 ⊕ N2), p.2)) : Finset ((N1 ⊕ N2) × ℕ)) :
        Set ((N1 ⊕ N2) × ℕ)) ⊆
        (Circuit.parComp R1 R2).tranSupp Fa (Circuit.push (Sum.map ein1 ein2) y) := by
    intro Fa y E hE q hq
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    rw [tranSuppR_iff R1 R2 hT, hinR]
    exact hE hp
  have hIO : (Circuit.parComp R1 R2).IOLabels (Sum.map ein1 ein2) (Sum.map eout1 eout2) := by
    refine ⟨hi1.sumMap hi2, range_sumMap ein1 ein2 _ _ hri1 hri2, ho1.sumMap ho2, ?_⟩
    rw [← hT] at hro2
    exact range_sumMap eout1 eout2 _ _ hro1 hro2
  have hcor : FDCorrect (Circuit.parComp R1 R2) (Sum.map ein1 ein2) (Sum.map eout1 eout2)
      (D1in.sum D2in) (D1out.sum D2out) (inlFam E1det ∪ inrFam E2det)
      {o | ∃ o1 ∈ O1, ∃ o2 ∈ O2, o = fun x : A1 × A2 => (o1 x.1, o2 x.2)} := by
    intro x
    obtain ⟨⟨o1, ho1', hx1⟩, hd1⟩ := hcor1 x.1
    obtain ⟨⟨o2, ho2', hx2⟩, hd2⟩ := hcor2 x.2
    refine ⟨⟨fun x => (o1 x.1, o2 x.2), ⟨o1, ho1', o2, ho2', rfl⟩, ?_⟩, ?_⟩
    · rw [hout, faultL_noFault, faultR_noFault]
      exact congrArg₂ Sum.elim hx1 hx2
    · rintro E (⟨E1, hE1, rfl⟩ | ⟨E2, hE2, rfl⟩) q hq
      · simp only [Finset.mem_image] at hq
        obtain ⟨p, hp, rfl⟩ := hq
        rw [tranSuppL_iff, hinL, faultL_noFault]
        exact hd1 E1 hE1 p hp
      · simp only [Finset.mem_image] at hq
        obtain ⟨p, hp, rfl⟩ := hq
        rw [tranSuppR_iff R1 R2 hT, hinR, faultR_noFault]
        exact hd2 E2 hE2 p hp
  refine ⟨⟨hIO, hcor, ?_⟩, ?_⟩
  · intro x y hdev Fa _ hav
    obtain ⟨hdev1, hdev2⟩ := hdevsplit x y hdev
    obtain ⟨hav1, hav2⟩ := havsplit Fa (Circuit.push (Sum.map ein1 ein2) y) hav
    rcases hdet1 x.1 _ hdev1 _ trivial hav1 with hd1 | ⟨E, hE, hEs⟩
    · rcases hdet2 x.2 _ hdev2 _ trivial hav2 with hd2 | ⟨E, hE, hEs⟩
      · obtain ⟨c1, ⟨o1, ho1', rfl⟩, hc1⟩ := hd1
        obtain ⟨c2, ⟨o2, ho2', rfl⟩, hc2⟩ := hd2
        left
        refine ⟨(D1out.sum D2out).enc ((fun x : A1 × A2 => (o1 x.1, o2 x.2)) x),
          ⟨_, ⟨o1, ho1', o2, ho2', rfl⟩, rfl⟩, ?_⟩
        rw [hout]
        exact hdevcomb _ _ _ _ hc1 hc2
      · right
        exact ⟨_, Or.inr ⟨E, hE, rfl⟩, htrR Fa y E hEs⟩
    · right
      exact ⟨_, Or.inl ⟨E, hE, rfl⟩, htrL Fa y E hEs⟩
  · intro hm1 hm2 y Fa _ hav
    obtain ⟨hav1, hav2⟩ := havsplit Fa (Circuit.push (Sum.map ein1 ein2) y) hav
    rcases hm1 (fun i => y (Sum.inl i)) _ trivial hav1 with ⟨x1, hd1⟩ | ⟨E, hE, hEs⟩
    · rcases hm2 (fun i => y (Sum.inr i)) _ trivial hav2 with ⟨x2, hd2⟩ | ⟨E, hE, hEs⟩
      · obtain ⟨c1, ⟨o1, ho1', rfl⟩, hc1⟩ := hd1
        obtain ⟨c2, ⟨o2, ho2', rfl⟩, hc2⟩ := hd2
        left
        refine ⟨(x1, x2), (D1out.sum D2out).enc ((fun x : A1 × A2 => (o1 x.1, o2 x.2)) (x1, x2)),
          ⟨_, ⟨o1, ho1', o2, ho2', rfl⟩, rfl⟩, ?_⟩
        rw [hout]
        exact hdevcomb _ _ _ _ hc1 hc2
      · right
        exact ⟨_, Or.inr ⟨E, hE, rfl⟩, htrR Fa y E hEs⟩
    · right
      exact ⟨_, Or.inl ⟨E, hE, rfl⟩, htrL Fa y E hEs⟩
