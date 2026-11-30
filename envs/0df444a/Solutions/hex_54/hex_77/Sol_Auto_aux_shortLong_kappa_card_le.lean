-- Prove2me | solution 1 for Auto.aux_shortLong_kappa_card_le
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-30T00:27:34.025386+00:00
-- url     : https://prove2.me/submissions/8038aab6-4a79-4ea6-b12a-afd14f4cdda4

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

private lemma zpow_interval_unique {x : ℝ} {k l : ℤ}
    (hk : (2 : ℝ) ^ k ≤ x ∧ x < (2 : ℝ) ^ (k + 1))
    (hl : (2 : ℝ) ^ l ≤ x ∧ x < (2 : ℝ) ^ (l + 1)) :
    k = l := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hkl : k + 1 ≤ l := by omega
    have hpow : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ l := by
      exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hkl
    linarith [hk.2, hl.1, hpow]
  · have hkl : l + 1 ≤ k := by omega
    have hpow : (2 : ℝ) ^ (l + 1) ≤ (2 : ℝ) ^ k := by
      exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hkl
    linarith [hl.2, hk.1, hpow]

public theorem solution {J : ℕ}
    (t : Fin (J + 1) → ℝ) (_htpos : ∀ j, 0 < t j)
    (kappa : Finset ℤ)
    (hkappa : ∀ k, k ∈ kappa ↔ ∃ j,
      (2 : ℝ) ^ k ≤ t j ∧ t j < (2 : ℝ) ^ (k + 1)) :
    kappa.card ≤ J + 1 := by
  classical
  let K := {k : ℤ // k ∈ kappa}
  let f : K → Fin (J + 1) := fun k =>
    Classical.choose ((hkappa k.1).mp k.2)

  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    change a.1 = b.1

    have haP :
        (2 : ℝ) ^ a.1 ≤ t (f a) ∧
          t (f a) < (2 : ℝ) ^ (a.1 + 1) := by
      exact Classical.choose_spec ((hkappa a.1).mp a.2)

    have hbP :
        (2 : ℝ) ^ b.1 ≤ t (f b) ∧
          t (f b) < (2 : ℝ) ^ (b.1 + 1) := by
      exact Classical.choose_spec ((hkappa b.1).mp b.2)

    have haPb :
        (2 : ℝ) ^ a.1 ≤ t (f b) ∧
          t (f b) < (2 : ℝ) ^ (a.1 + 1) := by
      simpa [hab] using haP

    exact zpow_interval_unique haPb hbP

  calc
    kappa.card = kappa.attach.card := by simp
    _ = (kappa.attach.image f).card := by
      exact (Finset.card_image_of_injective (s := kappa.attach) (f := f) hf).symm
    _ ≤ Fintype.card (Fin (J + 1)) := by
      simpa using Finset.card_le_univ (kappa.attach.image f)
    _ = J + 1 := by simp
