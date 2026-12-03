-- Prove2me | solution 1 for EFXCounterex.Submodular.proposition_3_2
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:14:03.407669+00:00
-- url     : https://prove2.me/submissions/96d9da34-f759-4842-964a-ab5d6ecd918f

import Mathlib
import Definitions.hex_19.hex_29.Def_LittleCharity_EFX_Setting
import Definitions.hex_ca.hex_32.Def_EFXCounterex_Submodular_Setting
import Definitions.hex_4e.hex_a2.Def_EFXCounterex_Submodular_Instance

open EFXCounterex.Submodular

set_option maxHeartbeats 0

private def uNat (i : Fin 3) (S : Finset (Fin 8)) : ℕ :=
  if S.card = 0 then 0
  else if S.card = 1 then 1
  else S.offDiag.sup fun p => pairVal i (kind p.1) (kind p.2)

private lemma u_eq_cast (i : Fin 3) (S : Finset (Fin 8)) :
    u i S = (uNat i S : ℝ) := by
  unfold u uNat
  split_ifs <;> norm_num

private def uEFX (X : Fin 3 → Finset (Fin 8)) : Prop :=
  ∀ i j : Fin 3, ∀ g ∈ X j, uNat i ((X j).erase g) ≤ uNat i (X i)

private instance (X : Fin 3 → Finset (Fin 8)) : Decidable (uEFX X) := by
  unfold uEFX
  infer_instance

private instance (X : Fin 3 → Finset (Fin 8)) : Decidable (IsForcedAllocation X) := by
  unfold IsForcedAllocation
  infer_instance

private instance (X : Fin 3 → Finset (Fin 8)) : Decidable (IsAllocation X) := by
  unfold IsAllocation LittleCharity.EFX.IsPartialAllocation Pairwise
  infer_instance

private def assigned (f : Fin 8 → Fin 3) (i : Fin 3) : Finset (Fin 8) :=
  Finset.univ.filter fun g => f g = i

private def witnessPerm0 : Equiv.Perm (Fin 3) :=
  { toFun := ![0, 1, 2]
    invFun := ![0, 1, 2]
    left_inv := by decide +kernel
    right_inv := by decide +kernel }

private def witnessPerm1 : Equiv.Perm (Fin 3) :=
  { toFun := ![0, 2, 1]
    invFun := ![0, 2, 1]
    left_inv := by decide +kernel
    right_inv := by decide +kernel }

private def witnessPerm2 : Equiv.Perm (Fin 3) :=
  { toFun := ![1, 0, 2]
    invFun := ![1, 0, 2]
    left_inv := by decide +kernel
    right_inv := by decide +kernel }

private def witnessPerm3 : Equiv.Perm (Fin 3) :=
  { toFun := ![1, 2, 0]
    invFun := ![2, 0, 1]
    left_inv := by decide +kernel
    right_inv := by decide +kernel }

private def witnessPerm4 : Equiv.Perm (Fin 3) :=
  { toFun := ![2, 0, 1]
    invFun := ![1, 2, 0]
    left_inv := by decide +kernel
    right_inv := by decide +kernel }

private def witnessPerm5 : Equiv.Perm (Fin 3) :=
  { toFun := ![2, 1, 0]
    invFun := ![2, 1, 0]
    left_inv := by decide +kernel
    right_inv := by decide +kernel }

private def forcedWitness : Fin 24 →
    (Equiv.Perm (Fin 3)) × Fin 8 × Fin 8 × Fin 8 × Fin 8 :=
  ![(witnessPerm0, 0, 1, 2, 3),
    (witnessPerm0, 0, 1, 3, 2),
    (witnessPerm0, 1, 0, 2, 3),
    (witnessPerm0, 1, 0, 3, 2),
    (witnessPerm1, 0, 1, 4, 5),
    (witnessPerm1, 0, 1, 5, 4),
    (witnessPerm1, 1, 0, 4, 5),
    (witnessPerm1, 1, 0, 5, 4),
    (witnessPerm2, 2, 3, 0, 1),
    (witnessPerm2, 2, 3, 1, 0),
    (witnessPerm2, 3, 2, 0, 1),
    (witnessPerm2, 3, 2, 1, 0),
    (witnessPerm3, 2, 3, 4, 5),
    (witnessPerm3, 2, 3, 5, 4),
    (witnessPerm3, 3, 2, 4, 5),
    (witnessPerm3, 3, 2, 5, 4),
    (witnessPerm4, 4, 5, 0, 1),
    (witnessPerm4, 4, 5, 1, 0),
    (witnessPerm4, 5, 4, 0, 1),
    (witnessPerm4, 5, 4, 1, 0),
    (witnessPerm5, 4, 5, 2, 3),
    (witnessPerm5, 4, 5, 3, 2),
    (witnessPerm5, 5, 4, 2, 3),
    (witnessPerm5, 5, 4, 3, 2)]

private def witnessValid (w : Fin 24) : Prop :=
  let d := forcedWitness w
  kind d.2.1 = .typ (d.1 0) ∧ kind d.2.2.1 = .typ (d.1 0) ∧
  d.2.1 ≠ d.2.2.1 ∧ kind d.2.2.2.1 = .typ (d.1 1) ∧
  kind d.2.2.2.2 = .typ (d.1 1) ∧ d.2.2.2.1 ≠ d.2.2.2.2

private instance (w : Fin 24) : Decidable (witnessValid w) := by
  unfold witnessValid
  infer_instance

private theorem listed_witness_valid : ∀ w : Fin 24, witnessValid w := by
  decide +kernel

private def fastForced (X : Fin 3 → Finset (Fin 8)) : Prop :=
  ∃ w : Fin 24,
    let d := forcedWitness w
    X (d.1 0) = {d.2.1, gy} ∧
    X (d.1 1) = insert d.2.2.2.1 (insert gx (typeGoods (d.1 2))) ∧
    X (d.1 2) = {d.2.2.1, d.2.2.2.2}

private instance (X : Fin 3 → Finset (Fin 8)) : Decidable (fastForced X) := by
  unfold fastForced
  infer_instance

private lemma fastForced_correct (X : Fin 3 → Finset (Fin 8))
    (h : fastForced X) : IsForcedAllocation X := by
  rcases h with ⟨w, h0, h1, h2⟩
  rcases listed_witness_valid w with ⟨ha₁, ha₂, ha, hb₁, hb₂, hb⟩
  exact ⟨(forcedWitness w).1, (forcedWitness w).2.1,
    (forcedWitness w).2.2.1, (forcedWitness w).2.2.2.1,
    (forcedWitness w).2.2.2.2, ha₁, ha₂, ha, hb₁, hb₂, hb, h0, h1, h2⟩

set_option maxRecDepth 100000 in
private theorem vector_efx_forced :
    ∀ a b c d e f g h : Fin 3,
      uEFX (assigned ![a, b, c, d, e, f, g, h]) →
      fastForced (assigned ![a, b, c, d, e, f, g, h]) := by
  intro a b c d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide +kernel

private theorem owner_efx_forced :
    ∀ f : Fin 8 → Fin 3, uEFX (assigned f) → IsForcedAllocation (assigned f) := by
  intro f h
  have hf : f = ![f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7] := by
    funext g
    fin_cases g <;> rfl
  have hx := congrArg assigned hf
  apply fastForced_correct
  rw [hx] at h ⊢
  exact vector_efx_forced (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) h

private def forcedProfile (σ : Equiv.Perm (Fin 3)) (a₁ a₂ b₁ b₂ : Fin 8)
    (i : Fin 3) : Finset (Fin 8) :=
  if i = σ 0 then {a₁, gy}
  else if i = σ 1 then insert b₁ (insert gx (typeGoods (σ 2)))
  else {a₂, b₂}

-- Replace the existing forced_profile_valid block with the two lemmas below.
-- The definitions forcedProfile, uEFX, and their Decidable instances are unchanged.
-- Each guard precedes the next finite quantifier, so failed guards stop that branch.

set_option maxRecDepth 100000 in
private theorem forced_profile_valid_guarded :
    ∀ σ : Equiv.Perm (Fin 3),
    ∀ a₁ : Fin 8, kind a₁ = .typ (σ 0) →
    ∀ a₂ : Fin 8, kind a₂ = .typ (σ 0) → a₁ ≠ a₂ →
    ∀ b₁ : Fin 8, kind b₁ = .typ (σ 1) →
    ∀ b₂ : Fin 8, kind b₂ = .typ (σ 1) → b₁ ≠ b₂ →
      IsAllocation (forcedProfile σ a₁ a₂ b₁ b₂) ∧
        uEFX (forcedProfile σ a₁ a₂ b₁ b₂) := by
  decide +kernel

private theorem forced_profile_valid :
    ∀ (σ : Equiv.Perm (Fin 3)) (a₁ a₂ b₁ b₂ : Fin 8),
      kind a₁ = .typ (σ 0) → kind a₂ = .typ (σ 0) → a₁ ≠ a₂ →
      kind b₁ = .typ (σ 1) → kind b₂ = .typ (σ 1) → b₁ ≠ b₂ →
      IsAllocation (forcedProfile σ a₁ a₂ b₁ b₂) ∧
        uEFX (forcedProfile σ a₁ a₂ b₁ b₂) := by
  intro σ a₁ a₂ b₁ b₂ ha₁ ha₂ ha hb₁ hb₂ hb
  exact forced_profile_valid_guarded σ a₁ ha₁ a₂ ha₂ ha b₁ hb₁ b₂ hb₂ hb

private lemma allocation_is_assigned (X : Fin 3 → Finset (Fin 8))
    (hX : IsAllocation X) : ∃ f : Fin 8 → Fin 3, assigned f = X := by
  classical
  have covered : ∀ g : Fin 8, ∃ i : Fin 3, g ∈ X i := by
    intro g
    by_contra h
    have hnot : g ∉ Finset.univ.biUnion X := by
      simpa only [Finset.mem_biUnion, Finset.mem_univ, true_and] using h
    have hp : g ∈ LittleCharity.EFX.pool X :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ g, hnot⟩
    rw [hX.2] at hp
    simpa using hp
  choose f hf using covered
  refine ⟨f, ?_⟩
  funext i
  apply Finset.ext
  intro g
  simp only [assigned, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    simpa only [h] using hf g
  · intro hg
    by_contra h
    exact Finset.disjoint_left.mp (hX.1 h) (hf g) hg

theorem solution (X : Fin 3 → Finset (Fin 8)) :
    (IsAllocation X ∧ LittleCharity.EFX.IsEFX u X) ↔ IsForcedAllocation X := by
  constructor
  · rintro ⟨hX, hEFX⟩
    obtain ⟨f, rfl⟩ := allocation_is_assigned X hX
    apply owner_efx_forced f
    intro i j g hg
    have h := hEFX i j g hg
    rw [u_eq_cast, u_eq_cast] at h
    exact_mod_cast h
  · rintro ⟨σ, a₁, a₂, b₁, b₂, ha₁, ha₂, ha, hb₁, hb₂, hb, h0, h1, h2⟩
    have heq : X = forcedProfile σ a₁ a₂ b₁ b₂ := by
      funext i
      obtain ⟨k, rfl⟩ := σ.surjective i
      fin_cases k
      · simpa [forcedProfile] using h0
      · simpa [forcedProfile] using h1
      · simpa [forcedProfile] using h2
    rw [heq]
    have hv := forced_profile_valid σ a₁ a₂ b₁ b₂ ha₁ ha₂ ha hb₁ hb₂ hb
    refine ⟨hv.1, ?_⟩
    intro i j g hg
    have h := hv.2 i j g hg
    rw [u_eq_cast, u_eq_cast]
    exact_mod_cast h
