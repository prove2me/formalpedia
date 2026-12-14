-- Prove2me | solution 1 for CoupledLayerCodes.eq_B2
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T11:51:54.690021+00:00
-- url     : https://prove2.me/submissions/26a22a7a-79d7-4265-8a31-4ad119fd4696

import Mathlib
import Definitions.hex_1f.hex_ae.Def_CoupledLayerCodes_Pauli
import Definitions.hex_96.hex_b3.Def_CoupledLayerCodes_CSS
import Definitions.hex_ea.hex_fb.Def_CoupledLayerCodes_Quotient
import Definitions.hex_bb.hex_f4.Def_CoupledLayerCodes_Cells

open CoupledLayerCodes

namespace P2M_8ba08b6c

lemma zmod2_cases (k : ZMod 2) : k = 0 ∨ k = 1 := by
  revert k; decide

lemma gpar_mul {G : Type*} [Group G] (γ : G →* Multiplicative (ZMod 2)) (g h : G) :
    gpar γ (g * h) = gpar γ g + gpar γ h := by
  simp [gpar]

lemma gpar_one {G : Type*} [Group G] (γ : G →* Multiplicative (ZMod 2)) :
    gpar γ 1 = 0 := by
  simp [gpar]

lemma omegaX_eq_sum {Q : Type*} (P : Pauli Q) :
    omegaX P = P.sum (fun q a => a.1 • pauliAt PauliType.X (q, (0 : ZMod 2)) +
      a.2 • pauliAt PauliType.X (q, (1 : ZMod 2))) := rfl

lemma omegaZ_eq_sum {Q : Type*} (P : Pauli Q) :
    omegaZ P = P.sum (fun q a => a.1 • pauliAt PauliType.Z (q, (1 : ZMod 2)) +
      a.2 • pauliAt PauliType.Z (q, (0 : ZMod 2))) := rfl

lemma relabel_pauliAt {X Y : Type*} (σ : X → Y) (τ : PauliType) (x : X) :
    relabel σ (pauliAt τ x) = pauliAt τ (σ x) := by
  simp [relabel, pauliAt, single, Finsupp.mapDomain_single]

lemma relabel_add {X Y : Type*} (σ : X → Y) (P P' : Pauli X) :
    relabel σ (P + P') = relabel σ P + relabel σ P' := by
  simp [relabel, Finsupp.mapDomain_add]

lemma relabel_smul {X Y : Type*} (σ : X → Y) (c : ZMod 2) (P : Pauli X) :
    relabel σ (c • P) = c • relabel σ P := by
  simp [relabel, Finsupp.mapDomain_smul]

lemma relabel_omegaX {Q : Type*} (σ : Q × ZMod 2 → Q × ZMod 2) (P : Pauli Q) :
    relabel σ (omegaX P) = P.sum (fun q a => a.1 • pauliAt PauliType.X (σ (q, 0)) +
      a.2 • pauliAt PauliType.X (σ (q, 1))) := by
  rw [omegaX_eq_sum]
  unfold relabel
  unfold Finsupp.sum
  rw [Finsupp.mapDomain_finsetSum]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finsupp.mapDomain_add, Finsupp.mapDomain_smul, Finsupp.mapDomain_smul]
  simp [pauliAt, single, Finsupp.mapDomain_single]

lemma relabel_omegaZ {Q : Type*} (σ : Q × ZMod 2 → Q × ZMod 2) (P : Pauli Q) :
    relabel σ (omegaZ P) = P.sum (fun q a => a.1 • pauliAt PauliType.Z (σ (q, 1)) +
      a.2 • pauliAt PauliType.Z (σ (q, 0))) := by
  rw [omegaZ_eq_sum]
  unfold relabel
  unfold Finsupp.sum
  rw [Finsupp.mapDomain_finsetSum]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finsupp.mapDomain_add, Finsupp.mapDomain_smul, Finsupp.mapDomain_smul]
  simp [pauliAt, single, Finsupp.mapDomain_single]

lemma omegaX_permute {Q : Type*} (σ : Q → Q) (u : Cliff1) (P : Pauli Q) :
    omegaX (permute σ u P) = P.sum (fun q a => (u a).1 • pauliAt PauliType.X (σ q, (0 : ZMod 2)) +
      (u a).2 • pauliAt PauliType.X (σ q, (1 : ZMod 2))) := by
  rw [omegaX_eq_sum]
  unfold permute
  rw [Finsupp.sum_mapDomain_index]
  · rw [Finsupp.sum_mapRange_index]
    intro q
    simp
  · intro q
    simp
  · intro q a b
    simp only [Prod.fst_add, Prod.snd_add, add_smul]
    abel

lemma omegaZ_permute {Q : Type*} (σ : Q → Q) (u : Cliff1) (P : Pauli Q) :
    omegaZ (permute σ u P) = P.sum (fun q a => (u a).1 • pauliAt PauliType.Z (σ q, (1 : ZMod 2)) +
      (u a).2 • pauliAt PauliType.Z (σ q, (0 : ZMod 2))) := by
  rw [omegaZ_eq_sum]
  unfold permute
  rw [Finsupp.sum_mapDomain_index]
  · rw [Finsupp.sum_mapRange_index]
    intro q
    simp
  · intro q
    simp
  · intro q a b
    simp only [Prod.fst_add, Prod.snd_add, add_smul]
    abel

end P2M_8ba08b6c

open P2M_8ba08b6c

theorem solution {G Q : Type*} [Group G] (act : Q → G → Q) (γ : G →* Multiplicative (ZMod 2))
    (hact : IsRightAction act) (hfree : IsFreeRight act) :
    IsRightAction (dblAct act γ) ∧ IsFreeRight (dblAct act γ) ∧
    ∀ (P : Pauli Q) (g : G),
      relabel (fun p => dblAct act γ p g) (omegaX P) = omegaX (actR act (emCliff γ) g P) ∧
      relabel (fun p => dblAct act γ p g) (omegaZ P) = omegaZ (actR act (emCliff γ) g P) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro p
    simp [dblAct, hact.1, gpar_one]
  · intro p g h
    simp [dblAct, hact.2, gpar_mul, add_assoc]
  · intro p g hp
    apply hfree p.1 g
    have := congrArg Prod.fst hp
    simpa [dblAct] using this
  · intro P g
    unfold actR
    rw [relabel_omegaX, relabel_omegaZ, omegaX_permute, omegaZ_permute]
    have hk : emCliff γ g = hadPow (gpar γ g) := rfl
    rw [hk]
    simp only [dblAct]
    rcases zmod2_cases (gpar γ g) with h0 | h1
    · rw [h0]
      simp [hadPow]
    · rw [h1]
      have : hadPow 1 = hadamard := by simp [hadPow]
      rw [this]
      constructor
      · apply Finsupp.sum_congr
        intro q _
        simp [hadamard]
        rw [show (1 : ZMod 2) + 1 = 0 from by decide, add_comm]
      · apply Finsupp.sum_congr
        intro q _
        simp [hadamard]
        rw [show (1 : ZMod 2) + 1 = 0 from by decide, add_comm]
