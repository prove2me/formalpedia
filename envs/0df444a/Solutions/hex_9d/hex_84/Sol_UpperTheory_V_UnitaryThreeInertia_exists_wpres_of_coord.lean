-- Prove2me | solution 1 for UpperTheory.V.UnitaryThreeInertia.exists_wpres_of_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:38:37.093278+00:00
-- url     : https://prove2.me/submissions/e43bc7e8-cc5b-414f-92c0-38410eb8cdb2

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_25.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_MvPowerSeriesEvalOfPowMem
import Definitions.hex_d8.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_WPresGen
import Theorems.hex_69.hex_96.Thm_UpperTheory_V_UnitaryThreeInertia_algHom_mem_max
import Theorems.hex_db.hex_be.Thm_UpperTheory_V_UnitaryThreeInertia_isCO_quot
import Theorems.hex_14.hex_59.Thm_UpperTheory_V_UnitaryThreeInertia_isCO_powerSeries
import Theorems.hex_2f.hex_43.Thm_UpperTheory_V_UnitaryThreeInertia_max_le_of_gen
import Theorems.hex_ed.hex_3a.Thm_UpperTheory_V_UnitaryThreeInertia_surjective_of_max_le
import Theorems.hex_89.hex_27.Thm_UpperTheory_V_UnitaryThreeInertia_max_le_erase
import Theorems.hex_4a.hex_77.Thm_UpperTheory_V_UnitaryThreeInertia_algHom_weight
import Theorems.hex_f7.hex_5e.Thm_UpperTheory_V_UnitaryThreeInertia_wcomp_eq_of_nilp
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_f5.hex_74.Thm_GlobalTheory_eq_of_forall_sub_mem_ideal_pow
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_b5.hex_a3.Thm_UpperTheory_V_Alg_wcomp_mem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom



set_option autoImplicit false
noncomputable section
open IsLocalRing MvPowerSeries UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.UnitaryThreeInertia
namespace UpperTheory.V.UnitaryThreeInertia
theorem _root_.solution {O R : Type} [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O]
    [CommRing R] [Algebra O R] [IsCO O R] {S : Type} (x : S → R) (w : S → ℤ) (hx : ∀ s, x s ∈ maximalIdeal R)
    (hgen : ∀ (R' : Type) [CommRing R'] [Algebra O R'] [IsCO O R'] (f f' : R →ₐ[O] R'),
      (∀ s, f (x s) = f' (x s)) → f = f')
    (hst : ∀ (R' : Type) [CommRing R'] [Algebra O R'] [IsCO O R'] (f : R →ₐ[O] R') (t : R'ˣ),
      ∃ f' : R →ₐ[O] R', ∀ s, f' (x s) = ((t ^ w s : R'ˣ) : R') * f (x s)) :
    ∃ W : WPres O ℤ R, (∀ i, ∃ s, W.wt i = w s ∧ W.z i = x s) ∧
      (∀ j y, y ∈ W.part j ↔ ∀ (R' : Type) [CommRing R'] [Algebra O R'] [IsCO O R'] (f f' : R →ₐ[O] R') (t : R'ˣ),
        (∀ s, f' (x s) = ((t ^ w s : R'ˣ) : R') * f (x s)) → f' y = ((t ^ j : R'ˣ) : R') * f y) ∧
      ∀ f, W.π f = 0 → ∀ i, coeff (Finsupp.single i 1) f ∈ maximalIdeal O := by
  classical
  haveI hcomp : IsAdicComplete (maximalIdeal R) R := IsCO.complete (O := O)
  set N : Ideal R := Ideal.map (algebraMap O R) (maximalIdeal O) with hN
  have h5 := max_le_of_gen (O := O) x hx hgen
  have hfin : ∃ T : Finset S, maximalIdeal R ≤ Ideal.span (x '' ↑T) ⊔ N ⊔ maximalIdeal R ^ 2 := by
    have hfg : (maximalIdeal R).FG := IsNoetherian.noetherian _
    have hc := (Submodule.fg_iff_compact _).1 hfg
    let g : Option S → Ideal R := fun o => Option.elim o (N ⊔ maximalIdeal R ^ 2) (fun s => Ideal.span {x s})
    have hle : maximalIdeal R ≤ ⨆ o, g o := by
      rw [iSup_option]
      refine h5.trans ?_
      have hr : Ideal.span (Set.range x) = ⨆ s, g (some s) := Submodule.span_range_eq_iSup
      rw [hr]
      exact sup_le (sup_le le_sup_right (le_sup_left.trans le_sup_left)) (le_sup_right.trans le_sup_left)
    obtain ⟨s0, hs0⟩ := CompleteLattice.IsCompactElement.exists_finset_of_le_iSup _ hc g hle
    refine ⟨s0.eraseNone, hs0.trans (iSup₂_le fun o ho => ?_)⟩
    cases o with
    | none => exact sup_le (le_sup_right.trans le_sup_left) le_sup_right
    | some s =>
      exact (Ideal.span_mono (Set.singleton_subset_iff.2
        (Set.mem_image_of_mem x (Finset.mem_coe.2 (Finset.mem_eraseNone.2 ho))))).trans
        (le_sup_left.trans le_sup_left)
  have hex : ∃ n, ∃ T : Finset S, T.card = n ∧ maximalIdeal R ≤ Ideal.span (x '' ↑T) ⊔ N ⊔ maximalIdeal R ^ 2 := by
    obtain ⟨T, hT⟩ := hfin
    exact ⟨_, T, rfl, hT⟩
  obtain ⟨T, hTc, hT⟩ := Nat.find_spec hex
  have hmin : ∀ T' : Finset S, maximalIdeal R ≤ Ideal.span (x '' ↑T') ⊔ N ⊔ maximalIdeal R ^ 2 → T.card ≤ T'.card :=
    fun T' h => hTc ▸ Nat.find_min' hex ⟨T', rfl, h⟩
  let xs : T → R := fun k => x k.1
  have hxs : ∀ k, xs k ∈ maximalIdeal R := fun k => hx k.1
  let wt : T → ℤ := fun k => w k.1
  let π : MvPowerSeries T O →ₐ[O] R := GlobalTheory.mvEvalAdic O (maximalIdeal R) xs hxs
  have hπX : ∀ k, π (X k) = x k.1 := fun k => GlobalTheory.mvEvalAdic_X _ _ hxs k
  have hz : ∀ k, π (X k) ∈ maximalIdeal R := fun k => (hπX k).symm ▸ hx k.1
  have hrange : Set.range (fun k => π (X k)) = x '' ↑T := by
    ext y
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k.1, k.2, (hπX k).symm⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨⟨s, hs⟩, hπX _⟩
  have hsurj : Function.Surjective π := surjective_of_max_le π hz (by rw [hrange]; exact hT)
  have hkey : ∀ (j : ℤ) (G : MvPowerSeries T O),
      (∀ (R' : Type) [CommRing R'] [Algebra O R'] [IsCO O R'] (f f' : R →ₐ[O] R') (t : R'ˣ),
        (∀ s, f' (x s) = ((t ^ w s : R'ˣ) : R') * f (x s)) → f' (π G) = ((t ^ j : R'ˣ) : R') * f (π G)) →
      π (wcomp O wt j G) = π G := by
    intro j G hG
    apply GlobalTheory.eq_of_forall_sub_mem_ideal_pow (maximalIdeal R)
    intro n
    cases n with
    | zero => simp
    | succ n =>
      obtain ⟨hQ, hQn⟩ := isCO_quot (O := O) (maximalIdeal R ^ (n + 1))
        (Ideal.pow_le_self n.succ_ne_zero) le_rfl
      haveI := hQ
      haveI hP := isCO_powerSeries (O := O) (R := R ⧸ maximalIdeal R ^ (n + 1)) hQn
      let q : R →ₐ[O] R ⧸ maximalIdeal R ^ (n + 1) := Ideal.Quotient.mkₐ O _
      let f : R →ₐ[O] PowerSeries (R ⧸ maximalIdeal R ^ (n + 1)) :=
        (IsScalarTower.toAlgHom O (R ⧸ maximalIdeal R ^ (n + 1)) (PowerSeries (R ⧸ maximalIdeal R ^ (n + 1)))).comp q
      have hf : ∀ r, f r = PowerSeries.C (q r) := fun r => rfl
      have hu : IsUnit (PowerSeries.X + 1 : PowerSeries (R ⧸ maximalIdeal R ^ (n + 1))) := by
        rw [PowerSeries.isUnit_iff_constantCoeff]
        simp
      obtain ⟨f', hf'⟩ := hst _ f hu.unit
      have hmain := wcomp_eq_of_nilp wt (maximalIdeal _) hQn hu.unit hu.unit_spec (q.comp π) (f'.comp π)
        (fun k => algHom_mem_max q (hz k))
        (fun k => by
          simp only [AlgHom.comp_apply, hπX]
          rw [hf' k.1, hf])
        (G := G) (j := j) (by
          simp only [AlgHom.comp_apply]
          rw [hG _ f f' hu.unit hf', hf])
      simp only [AlgHom.comp_apply] at hmain
      exact Ideal.Quotient.eq.1 hmain
  have hhom : IsHomog O wt (RingHom.ker π) := by
    intro f hf j
    rw [RingHom.mem_ker] at hf ⊢
    rw [hkey j f (fun R' _ _ _ g g' t _ => by simp [hf]), hf]
  refine ⟨WPres.mk (↥T) wt π hsurj hhom, ?_, ?_, ?_⟩
  · intro i
    exact ⟨i.1, rfl, hπX i⟩
  · intro j y
    constructor
    · rintro ⟨G, hG, rfl⟩ R' _ _ _ f f' t h
      haveI : IsAdicComplete (maximalIdeal R') R' := IsCO.complete (O := O)
      have := algHom_weight wt (maximalIdeal R') (f.comp π) (f'.comp π) t
        (fun k => algHom_mem_max f (hz k)) (fun k => by simp only [AlgHom.comp_apply, hπX]; exact h k.1) hG
      simpa using this
    · intro h
      obtain ⟨G, rfl⟩ := hsurj y
      exact ⟨wcomp O wt j G, wcomp_mem O wt j G, hkey j G h⟩
  · intro f hf i
    by_contra hi
    have hu : IsUnit (coeff (Finsupp.single i 1) f) := by
      by_contra hnu
      exact hi ((IsLocalRing.mem_maximalIdeal _).2 hnu)
    have he := max_le_erase π hz (f := f) hf hu
    have hgood : maximalIdeal R ≤ Ideal.span (x '' ↑(T.erase i.1)) ⊔ N ⊔ maximalIdeal R ^ 2 := by
      refine hT.trans (sup_le (sup_le ?_ (le_sup_right.trans le_sup_left)) le_sup_right)
      rw [Ideal.span_le]
      rintro _ ⟨s, hs, rfl⟩
      by_cases hsi : s = i.1
      · subst hsi
        have hsub : Ideal.span ((fun k => π (X k)) '' {k | k ≠ i}) ≤ Ideal.span (x '' ↑(T.erase i.1)) := by
          apply Ideal.span_mono
          rintro _ ⟨k, hk, rfl⟩
          refine ⟨k.1, Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun h => hk (Subtype.ext h), k.2⟩), (hπX k).symm⟩
        have := hπX i
        rw [this] at he
        exact (sup_le_sup_right (sup_le_sup_right hsub _) _) he
      · exact (le_sup_left.trans le_sup_left :
          Ideal.span (x '' ↑(T.erase i.1)) ≤ Ideal.span (x '' ↑(T.erase i.1)) ⊔ N ⊔ maximalIdeal R ^ 2)
          (Ideal.subset_span ⟨s, Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hsi, hs⟩), rfl⟩)
    have := hmin _ hgood
    rw [Finset.card_erase_of_mem i.2] at this
    have hpos : 0 < T.card := Finset.card_pos.2 ⟨i.1, i.2⟩
    omega
end UpperTheory.V.UnitaryThreeInertia
