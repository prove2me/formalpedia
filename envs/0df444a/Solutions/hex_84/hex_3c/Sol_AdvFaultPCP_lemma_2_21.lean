-- Prove2me | solution 1 for AdvFaultPCP.lemma_2_21
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:16:13.444666+00:00
-- url     : https://prove2.me/submissions/2866f971-af79-4424-9a52-f3ce7cb0d4f8

import Definitions.hex_7c.hex_cc.Def_AdvFaultPCP_Codes
import Definitions.hex_d6.hex_37.Def_AdvFaultPCP_Circuits
import Definitions.hex_7a.hex_2a.Def_AdvFaultPCP_Gadgets

set_option autoImplicit false

open AdvFaultPCP

namespace L221

variable {F N : Type*} [Field F]

/-- The pre-fault state at timestep `t + 1` of the faulty run of `R[Fa]` on `Y`. -/
noncomputable def pre (R : Circuit F N) (Fa : Fault F N) (Y : N → F) (t : ℕ) : N → F :=
  Circuit.mask (R.act (t + 1)) (R.layer t (R.runF Fa Y t))

/-- The additive fault that adds, at each timestep, the error `Fa` introduces on the run on `Y`. -/
noncomputable def addFault (R : Circuit F N) (Fa : Fault F N) (Y : N → F) : Fault F N :=
  fun t s j => s j + (Fa t (pre R Fa Y t) j - pre R Fa Y t j)

lemma runF_addFault (R : Circuit F N) (Fa : Fault F N) (Y : N → F) :
    ∀ t, R.runF (addFault R Fa Y) Y t = R.runF Fa Y t := by
  intro t
  induction t with
  | zero => simp [Circuit.runF]
  | succ t ih =>
    simp only [Circuit.runF]
    rw [ih]
    congr 1
    funext j
    simp only [addFault, pre]
    ring

lemma isAdditive_addFault (R : Circuit F N) (Fa : Fault F N) (Y : N → F) :
    R.IsAdditive (addFault R Fa Y) := by
  intro t _
  exact ⟨fun j => Fa t (pre R Fa Y t) j - pre R Fa Y t j, fun s _ j _ => rfl⟩

lemma faultSupp_addFault (R : Circuit F N) (Fa : Fault F N) (Y : N → F) :
    R.faultSupp (addFault R Fa Y) ⊆ R.faultSupp Fa := by
  rintro ⟨j, t⟩ ⟨h1, h2, h3, s, _, hs⟩
  refine ⟨h1, h2, h3, pre R Fa Y (t - 1), ?_, ?_⟩
  · intro i hi
    have ht : t - 1 + 1 = t := by omega
    simp only [pre, Circuit.mask, ht, hi, if_false]
  · intro h
    apply hs
    simp only [addFault]
    simp only at h
    rw [h]
    ring

lemma avoids_mono {α : Type*} {ℰ : Set (Finset α)} {S S' : Set α} (hS : S' ⊆ S)
    (h : Avoids ℰ S) : Avoids ℰ S' :=
  fun E hE hES' => h E hE (hES'.trans hS)

end L221

open L221 in
theorem solution {F N ιin ιout Min Mout : Type*} [Field F] [Fintype F] [Fintype N]
    (R : Circuit F N) (ein : ιin → N) (eout : ιout → N) (Erun Edet : Set (Finset (N × ℕ)))
    (Din : DCode F ιin Min) (Dout : DCode F ιout Mout) (O : Set (Min → Mout)) :
    (IsFDGadgetP R.IsAdditive R ein eout Erun Din Dout Edet O →
      IsFDGadget R ein eout Erun Din Dout Edet O) ∧
    (IsMendingP R.IsAdditive R ein eout Erun Dout Edet O →
      IsMending R ein eout Erun Dout Edet O) := by
  have hout : ∀ (Fa : Fault F N) (y : ιin → F),
      R.outF (addFault R Fa (Circuit.push ein y)) ein eout y = R.outF Fa ein eout y := by
    intro Fa y
    funext i
    simp only [Circuit.outF, runF_addFault]
  have htran : ∀ (Fa : Fault F N) (y : ιin → F),
      R.tranSupp (addFault R Fa (Circuit.push ein y)) (Circuit.push ein y) =
        R.tranSupp Fa (Circuit.push ein y) := by
    intro Fa y
    ext p
    simp only [Circuit.tranSupp, Set.mem_setOf_eq, runF_addFault]
  refine ⟨?_, ?_⟩
  · rintro ⟨hio, hcor, hdet⟩
    refine ⟨hio, hcor, ?_⟩
    intro x y hdev Fa _ hav
    have := hdet x y hdev (addFault R Fa (Circuit.push ein y)) (isAdditive_addFault _ _ _)
      (avoids_mono (faultSupp_addFault _ _ _) hav)
    rwa [hout, htran] at this
  · intro hmend y Fa _ hav
    have := hmend y (addFault R Fa (Circuit.push ein y)) (isAdditive_addFault _ _ _)
      (avoids_mono (faultSupp_addFault _ _ _) hav)
    rwa [hout, htran] at this
