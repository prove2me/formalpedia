-- Prove2me | solution 1 for AdvFaultPCP.claim_5_7
-- status  : ACCEPTED   (disprove)
-- author  : @wurtle
-- created : 2026-12-17T23:22:06.145266+00:00
-- url     : https://prove2.me/submissions/c7d2f17d-0f55-44ed-9a89-76b08b919767

import Mathlib
import Definitions.hex_7c.hex_cc.Def_AdvFaultPCP_Codes
import Definitions.hex_d6.hex_37.Def_AdvFaultPCP_Circuits
import Definitions.hex_7a.hex_2a.Def_AdvFaultPCP_Gadgets
import Definitions.hex_13.hex_45.Def_AdvFaultPCP_AlphabetSim

set_option autoImplicit false

open AdvFaultPCP Circuit

namespace AdvFaultPCP.C57

lemma push_unit (y : Unit → ZMod 2) : push (fun i : Unit => i) y = y := by
  funext j
  unfold push
  rw [dif_pos (⟨j, rfl⟩ : ∃ i : Unit, i = j)]

/-- The one-dit identity circuit of time `0`. -/
def Rt0 : Circuit (ZMod 2) Unit := ⟨0, fun _ => Finset.univ, fun _ s => s⟩

/-- A circuit of time `0` with no active dit. -/
def R0 : Circuit (ZMod 2) (Fin 1 × Unit) := ⟨0, fun _ => ∅, fun _ s => s⟩

/-- The encoding of the full code `⊤ ⊆ F^{Unit}`. -/
noncomputable def E0 : (Unit → ZMod 2) ≃ₗ[ZMod 2] (⊤ : Submodule (ZMod 2) (Unit → ZMod 2)) :=
  Submodule.topEquiv.symm

lemma out_Rt0 (Fa : Fault (ZMod 2) Unit) (y : Unit → ZMod 2) :
    Rt0.outF Fa (fun i => i) (fun i => i) y = y := by
  funext i
  simp only [outF, Rt0, runF, mask, Finset.mem_univ, if_true, push_unit]

lemma enc_E0 (x : Unit → ZMod 2) :
    (DCode.ofSub (Fr := ZMod 2) E0 1).enc x = x := by
  funext i
  simp [DCode.ofSub, E0]

lemma h50_inst : IsFDGadget Rt0 (fun i : Unit => i) (fun i : Unit => i)
      (perStep (atLeast 0) Rt0.T) (DCode.ofSub (Fr := ZMod 2) E0 1)
      (DCode.ofSub (Fr := ZMod 2) E0 1) (detFamily Rt0.T (fun _ => ∅) 1)
      {fun x : Unit → ZMod 2 => x} ∧
    IsMending Rt0 (fun i : Unit => i) (fun i : Unit => i) (perStep (atLeast 0) Rt0.T)
      (DCode.ofSub (Fr := ZMod 2) E0 1) (detFamily Rt0.T (fun _ => ∅) 1)
      {fun x : Unit → ZMod 2 => x} := by
  refine ⟨⟨⟨fun _ _ h => h, ?_, fun _ _ h => h, ?_⟩, ?_, ?_⟩, ?_⟩
  · ext q; simp [Rt0]
  · ext q; simp [Rt0]
  · intro x
    refine ⟨⟨fun x => x, rfl, out_Rt0 _ _⟩, ?_⟩
    intro E hE
    obtain ⟨t, ht1, ht2, _⟩ := hE
    simp [Rt0] at ht2
    omega
  · intro x y hdev Fa _ _
    left
    rw [out_Rt0]
    simpa using hdev
  · intro y Fa _ _
    left
    refine ⟨y, ?_⟩
    rw [out_Rt0]
    refine ⟨(DCode.ofSub (Fr := ZMod 2) E0 1).enc y, by simp, ?_⟩
    rw [enc_E0, sub_self]
    intro E hE hsub
    have h1 : (1 : ℝ) ≤ E.card := hE
    have h2 : E = ∅ := by
      ext i
      simp only [Finset.notMem_empty, iff_false]
      intro hi
      have := hsub hi
      simp [supp] at this
    rw [h2] at h1
    norm_num at h1

end AdvFaultPCP.C57

open AdvFaultPCP.C57

theorem solution : ¬ (∀ {Fr Fq : Type} [Field Fr] [Fintype Fr] [Field Fq] [Fintype Fq] [Algebra Fr Fq]
    (κ : ℕ) (hκ : 1 ≤ κ) (hq : Fintype.card Fq = Fintype.card Fr ^ κ)
    (ϕ : (Fin κ → Fr) ≃ₗ[Fr] Fq) (hϕ : ∀ a : Fr, ϕ (Pi.single ⟨0, hκ⟩ a) = algebraMap Fr Fq a)
    {ι Kin Kout Nt : Type} [Fintype ι] [Fintype Kin] [Fintype Kout] [Fintype Nt] [DecidableEq Nt]
    (Cin Cout : Submodule Fq (ι → Fq)) (EncIn : (Kin → Fq) ≃ₗ[Fq] Cin)
    (EncOut : (Kout → Fq) ≃ₗ[Fq] Cout) (Rbar : (Kin → Fr) → (Kout → Fr))
    (Rt : Circuit Fq Nt) (ein eout : ι → Nt) (Et : ℕ → Finset Nt)
    (lamRun lamIn lamOut lamDet lamRunT lamInT lamOutT lamDetT : ℝ) (hrun : 0 ≤ lamRun)
    (hRunT : lamRunT = 3 * (κ : ℝ) ^ 3 * lamRun) (hIn : lamIn ≤ lamInT)
    (hOut : (κ : ℝ) * lamOutT ≤ lamOut) (hDet : lamDet ≤ lamDetT)
    (h50 : IsFDGadget Rt ein eout (perStep (atLeast lamRunT) Rt.T)
        (DCode.ofSub (Fr := Fr) EncIn lamInT) (DCode.ofSub (Fr := Fr) EncOut lamOutT)
        (detFamily Rt.T Et lamDetT) {Rbar} ∧
      IsMending Rt ein eout (perStep (atLeast lamRunT) Rt.T)
        (DCode.ofSub (Fr := Fr) EncOut lamOutT) (detFamily Rt.T Et lamDetT) {Rbar})
    (R : Circuit Fr (Fin κ × Nt)) (hsim : IsLiftSimulation ϕ Rt R),
    let E : ℕ → Finset (Fin κ × Nt) := fun t =>
      if κ ^ 3 ∣ t then Finset.univ ×ˢ Et (t / κ ^ 3) else ∅
    IsFDGadget R (fun p : ι × Fin κ => (p.2, ein p.1)) (fun p : ι × Fin κ => (p.2, eout p.1))
        (perStep (atLeast lamRun) R.T) (liftDCode ϕ EncIn lamIn) (liftDCode ϕ EncOut lamOut)
        (detFamily R.T E lamDet) {Rbar} ∧
      IsMending R (fun p : ι × Fin κ => (p.2, ein p.1)) (fun p : ι × Fin κ => (p.2, eout p.1))
        (perStep (atLeast lamRun) R.T) (liftDCode ϕ EncOut lamOut) (detFamily R.T E lamDet)
        {Rbar}) := by
  intro h
  have hϕ : ∀ a : ZMod 2, (LinearEquiv.funUnique (Fin 1) (ZMod 2) (ZMod 2))
      (Pi.single ⟨0, (le_rfl : (1 : ℕ) ≤ 1)⟩ a) = algebraMap (ZMod 2) (ZMod 2) a := by
    intro a
    simp
  have hsim : IsLiftSimulation (LinearEquiv.funUnique (Fin 1) (ZMod 2) (ZMod 2)) Rt0 R0 :=
    ⟨rfl, fun t ht => absurd ht (Nat.not_lt_zero _)⟩
  have hFD := h (Fr := ZMod 2) (Fq := ZMod 2) 1 le_rfl (by simp)
    (LinearEquiv.funUnique (Fin 1) (ZMod 2) (ZMod 2)) hϕ (ι := Unit) (Kin := Unit) (Kout := Unit)
    (Nt := Unit) ⊤ ⊤ E0 E0 (fun x => x) Rt0 (fun i => i) (fun i => i) (fun _ => ∅)
    0 1 1 1 0 1 1 1 le_rfl (by norm_num) le_rfl (by norm_num) le_rfl h50_inst R0 hsim
  have hran := hFD.1.1.2.1
  have hmem : ((0 : Fin 1), ()) ∈ Set.range (fun p : Unit × Fin 1 => (p.2, p.1)) :=
    ⟨((), 0), rfl⟩
  rw [hran] at hmem
  simp [R0] at hmem
