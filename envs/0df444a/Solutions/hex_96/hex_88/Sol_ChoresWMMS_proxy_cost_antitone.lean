-- Prove2me | solution 1 for ChoresWMMS.proxy_cost_antitone
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:10:53.755301+00:00
-- url     : https://prove2.me/submissions/0edb45d6-3ecb-4dcf-9bf9-4f8e2be2ceb5

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

namespace ChoresWMMS
namespace PCA

open Finset

variable {n m : ℕ}

theorem gw_pos (I : Instance (Fin n) (Fin m)) (hv : I.Valid) (r : ℕ) (h1 : 1 ≤ r)
    (hk : r ≤ numGroups I) : 0 < groupWeight I r := by
  unfold groupWeight
  rw [dif_pos ⟨h1, hk⟩]
  have hm := (weightValues I).orderEmbOfFin_mem rfl
    ⟨numGroups I - r, by simp only [numGroups] at *; omega⟩
  have key : ∀ x ∈ weightValues I, 0 < x := by
    intro x hx
    simp only [weightValues, mem_image] at hx
    obtain ⟨a, _, rfl⟩ := hx
    exact hv.1 a
  exact key _ hm

theorem gw_anti (I : Instance (Fin n) (Fin m)) (p q : ℕ) (hp : 1 ≤ p) (hpq : p ≤ q)
    (hq : q ≤ numGroups I) : groupWeight I q ≤ groupWeight I p := by
  unfold groupWeight
  rw [dif_pos (⟨by omega, hq⟩ : 1 ≤ q ∧ q ≤ numGroups I),
    dif_pos (⟨hp, by omega⟩ : 1 ≤ p ∧ p ≤ numGroups I)]
  apply ((weightValues I).orderEmbOfFin rfl).monotone
  show numGroups I - q ≤ numGroups I - p
  omega

theorem pc_eq (I : Instance (Fin n) (Fin m)) (r h : ℕ) :
    proxyCost I r h =
      let S := (Icc r (numGroups I)).filter fun q =>
        (h : ℝ) ≤ threshold I r + ∑ s ∈ Icc r q, (groupSize I s : ℝ)
      if hS : S.Nonempty then groupWeight I (S.min' hS) else 0 := rfl

end PCA
end ChoresWMMS

open ChoresWMMS ChoresWMMS.PCA Finset in
theorem solution {n m : ℕ} (I : ChoresWMMS.Instance (Fin n) (Fin m)) (hv : I.Valid)
    (r s h : ℕ) (hr : 1 ≤ r) (hsh : s ≤ h) :
    0 ≤ ChoresWMMS.proxyCost I r h ∧
      ChoresWMMS.proxyCost I r h ≤ ChoresWMMS.proxyCost I r s ∧
      (ChoresWMMS.proxyCost I r s = 0 → ChoresWMMS.proxyCost I r h = 0) := by
  set Ss := (Icc r (numGroups I)).filter fun q =>
        (s : ℝ) ≤ threshold I r + ∑ x ∈ Icc r q, (groupSize I x : ℝ) with hSs
  set Sh := (Icc r (numGroups I)).filter fun q =>
        (h : ℝ) ≤ threshold I r + ∑ x ∈ Icc r q, (groupSize I x : ℝ) with hSh
  have es : proxyCost I r s = if hS : Ss.Nonempty then groupWeight I (Ss.min' hS) else 0 :=
    pc_eq I r s
  have eh : proxyCost I r h = if hS : Sh.Nonempty then groupWeight I (Sh.min' hS) else 0 :=
    pc_eq I r h
  have hsub : Sh ⊆ Ss := by
    intro q hq
    rw [hSh, mem_filter] at hq
    rw [hSs, mem_filter]
    refine ⟨hq.1, le_trans ?_ hq.2⟩
    exact_mod_cast hsh
  have posmin : ∀ (T : Finset ℕ) (hT : T.Nonempty), T ⊆ Icc r (numGroups I) →
      0 < groupWeight I (T.min' hT) := by
    intro T hT hTs
    have := hTs (T.min'_mem hT)
    rw [mem_Icc] at this
    exact gw_pos I hv _ (by omega) this.2
  have hSsI : Ss ⊆ Icc r (numGroups I) := filter_subset _ _
  have hShI : Sh ⊆ Icc r (numGroups I) := filter_subset _ _
  by_cases hh : Sh.Nonempty
  · have hs' : Ss.Nonempty := hh.mono hsub
    rw [eh, es, dif_pos hh, dif_pos hs']
    refine ⟨(posmin Sh hh hShI).le, ?_, fun h0 => absurd h0 (posmin Ss hs' hSsI).ne'⟩
    have hle : Ss.min' hs' ≤ Sh.min' hh := Finset.min'_subset hh hsub
    have hm := hSsI (Ss.min'_mem hs')
    have hm2 := hShI (Sh.min'_mem hh)
    rw [mem_Icc] at hm hm2
    exact gw_anti I _ _ (by omega) hle hm2.2
  · rw [eh, dif_neg hh]
    refine ⟨le_rfl, ?_, fun _ => rfl⟩
    rw [es]
    split_ifs with hs'
    · exact (posmin Ss hs' hSsI).le
    · exact le_rfl
